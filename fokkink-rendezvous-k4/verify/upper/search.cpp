// Optional heuristic reconstruction. The proof uses only strategy.csv and verify.py.
// Compile with clang++ -O3 -std=c++17 search.cpp -o /tmp/search4
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Law = map<string, double>;
int hit[128][128];
constexpr int all_nine = 511;

void make_masks() {
    string p = "0123";
    int n = 0;
    do {
        bool ok = true;
        for (int i = 0; i < 4; ++i) if (p[i] == '0'+i) ok = false;
        if (ok) {
            for (int i = 0; i < 4; ++i) hit[p[i]]['0'+i] |= 1 << n;
            ++n;
        }
    } while (next_permutation(p.begin(), p.end()));
}

struct Search {
    int h, width, rounds;
    double restart;
    vector<string> words;
    vector<double> x;

    double cost(const string &a, const string &b) const {
        int s = all_nine, d = 0;
        for (int i = 0; s && i < h; ++i) {
            d += __builtin_popcount(s);
            s &= ~hit[a[i]][b[i]];
        }
        return (d + restart * __builtin_popcount(s)) / 9;
    }

    // Transfer mass from an expensive supported word to a cheap candidate.
    // g is the cost against the current mixture, half the quadratic gradient.
    double optimize(Law &law, int steps) {
        int n = law.size();
        words.clear();
        x.clear();
        for (auto &[w,m] : law) {
            words.push_back(w);
            x.push_back(m);
        }
        vector<double> a(n*n), g(n);
        for (int i = 0; i < n; ++i) for (int j = 0; j <= i; ++j) {
            double c = cost(words[i], words[j]);
            a[i*n+j] = a[j*n+i] = c;
            g[i] += c*x[j];
            if (i != j) g[j] += c*x[i];
        }
        for (int k = 0; k < steps; ++k) {
            int u = 0, v = -1;
            for (int i = 0; i < n; ++i) {
                if (g[i] < g[u]) u = i;
                if (x[i] > 0 && (v < 0 || g[i] > g[v])) v = i;
            }
            if (g[v]-g[u] < 1e-10) break;
            double curvature = a[u*n+u] + a[v*n+v] - 2*a[u*n+v];
            double t = min(x[v], (g[v]-g[u])/max(1e-12, curvature));
            x[u] += t;
            x[v] -= t;
            for (int i = 0; i < n; ++i) g[i] += t*(a[u*n+i]-a[v*n+i]);
        }
        double z = 0;
        law.clear();
        for (int i = 0; i < n; ++i) {
            z += g[i]*x[i];
            if (x[i] > 0) law[words[i]] = x[i];
        }
        return z;
    }

    struct Node {
        string w;
        vector<pair<int,int>> alive; // opponent index and surviving permutations
        double elapsed = 0, score = 0;
        bool operator<(const Node &b) const { return score < b.score; }
    };

    Node extend(const Node &a, char ch) const {
        Node b;
        int i = a.w.size();
        b.w = a.w + ch;
        b.elapsed = a.elapsed;
        double rem = 0;
        for (auto [j,s] : a.alive) {
            b.elapsed += x[j]*__builtin_popcount(s);
            s &= ~hit[ch][words[j][i]];
            if (s) {
                b.alive.emplace_back(j,s);
                rem += x[j]*__builtin_popcount(s);
            }
        }
        b.score = (b.elapsed + restart*rem)/9;
        return b;
    }

    // Beam search separately after each tour. Score a prefix as if it restarted now.
    double improve(Law &law, double z) const {
        Node root;
        for (int i = 0; i < int(x.size()); ++i)
            if (x[i] > 0) root.alive.emplace_back(i,all_nine);
        double best = 1e9;
        string tour = "123";
        do {
            Node a = root;
            for (char ch : tour) a = extend(a,ch);
            vector<Node> beam = {a};
            for (int i = 3; i < h; ++i) {
                vector<Node> candidates;
                for (auto &t : beam) for (char ch = '0'; ch <= '3'; ++ch)
                    candidates.push_back(extend(t,ch));
                int lim = min(int(candidates.size()),width);
                partial_sort(candidates.begin(), candidates.begin()+lim, candidates.end());
                candidates.resize(lim);
                beam = std::move(candidates);
            }
            best = min(best,beam[0].score);
            for (int j = 0; j < min(int(beam.size()),16); ++j)
                if (beam[j].score < z-1e-9) law.emplace(beam[j].w,0);
        } while (next_permutation(tour.begin(),tour.end()));
        return best;
    }

    Law run(const Law &seed) {
        mt19937 rng(57);
        Law law;
        double total = 0;
        for (auto &[key,m] : seed) {
            string w = key;
            while (int(w.size()) < h) w += char(48+rng()%4);
            law[w.substr(0,h)] += m;
            total += m;
        }
        for (auto &[w,m] : law) m /= total;
        for (int k = 0; k <= rounds; ++k) {
            double z = optimize(law, k == rounds ? 100000 : 3000);
            int n = law.size();
            if (k == rounds || (improve(law,z) > z-1e-9 && int(law.size()) == n)) {
                cerr << h << " moves, " << n << " words, score " << setprecision(13) << z << endl;
                break;
            }
        }
        // Round between stages to reproduce the original text checkpoints.
        for (auto &[w,m] : law) {
            ostringstream out;
            out << setprecision(15) << m;
            m = stod(out.str());
        }
        return law;
    }
};

int main() {
    make_masks();
    Law law;
    for (string w : {"123001300", "123133133", "123020203", "123312310", "123233123", "123000102"})
        law[w] = 1;
    for (Search s : {Search{9,32,64,3.41565}, Search{15,96,130,3.41565},
                     Search{18,96,180,3.41565}, Search{18,256,160,3.40926}})
        law = s.run(law);
    map<string,int> weights;
    vector<pair<double,string>> residuals;
    int remaining = 100000000;
    for (auto &[w,m] : law) {
        int k = int(m*1e8);
        weights[w] = k;
        remaining -= k;
        residuals.emplace_back(k-m*1e8,w);
    }
    sort(residuals.begin(),residuals.end());
    for (int i = 0; i < remaining; ++i) ++weights[residuals[i].second];
    cout << "word,weight\n";
    for (auto &[w,m] : weights) if (m > 0) cout << w << ',' << m << '\n';
}
