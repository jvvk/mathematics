// Enclose every x_i=frac(3*x_{i-1}/2), starting from x_0=1.
// A block is evaluated from a lower endpoint, truncating for subblocks.
// If successful, the returned integer is the exact digit polynomial sum
// sum digit[i] * 3^(n-i) * 2^i, 1 <= i <= n.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
vector<mpz_class> pow3;
const int guard=100;
unsigned long countsteps=0;
mpz_class block(const mpz_class& x, int k) { // lower bound x/2^(guard+n)
  int n=1<<k;
  if(k<=8){
    mpz_class y=x, sum=0, unit=mpz_class(1)<<(guard+n);
    for(int i=1;i<=n;i++){
      y*=3; y>>=1;
      sum*=3;
      if(y>=unit){ y-=unit; sum+=mpz_class(1)<<i; }
      if(y<=(unit>>50) || unit-y<=(unit>>50))
        throw runtime_error("orbit close to boundary at "+to_string(countsteps+1));
      ++countsteps;
    }
    return sum;
  }
  int m=n/2;
  mpz_class left=block(x>>m,k-1);
  mpz_class z=pow3[k-1]*x-(left<<(guard+n));
  mpz_class right=block(z>>(2*m),k-1);
  return left*pow3[k-1]+(right<<m);
}
int main(int argc,char** argv){
  int k=argc==2?stoi(argv[1]):20;
  if(k<0||k>30) return 1;
  pow3.push_back(3);
  for(int i=1;i<=k;i++)pow3.push_back(pow3.back()*pow3.back());
  mpz_class sum=block(mpz_class(1)<<(guard+(1<<k)),k);
  mpz_class rem=pow3[k]-sum;
  cout<<"steps "<<countsteps<<", passed all 2^-50 tests, final numerator mod 1000000007 = "<<rem%1000000007<<"\n";
}
