from pathlib import Path
import re,subprocess,tempfile,shutil
original=Path("main.tex").read_text()
preamble=r"""\documentclass[11pt]{amsart}
\usepackage[a4paper,margin=2.8cm]{geometry}
\usepackage{amssymb,mathtools,booktabs,microtype}
\usepackage[hidelinks]{hyperref}
\newtheorem{theorem}{Theorem}
\newtheorem{lemma}{Lemma}
\title[Biased corner percolation]{Universal exponents for corner percolation with biased line labels}
\author{Vamshi Jandhyala}
\address{London, United Kingdom}
\subjclass[2020]{60K35, 60G50, 60J65}
\keywords{corner percolation, hitomezashi, critical exponents, random walks, additive Brownian motion}
\date{Preprint, version 3, 27 December 2026 (version 2: 21 December 2026; version 1: 16 December 2026)}
""" + original[original.index(r'\newcommand{\E}'):original.index(r'\begin{document}')]
s=preamble+r"""\begin{document}
\begin{abstract}
In corner percolation each line of the square lattice carries an alternating matching.
We study independent line labels with arbitrary fixed probabilities in $(0,1)$, possibly different in the two directions.
We obtain the exponents $(1+\sqrt{17})/4$ and $(5-\sqrt{17})/4$ found by Pete for fair labels.
For a common bias in both directions, a preprint of Zixuan He, posted two days before version~1 of this paper and since removed, reports by a different argument that the leading coefficient of the mean loop length at exact excursion height does not vanish.
What is new here is unequal biases, the exponent of the diameter tail and the exponent of the mean length at exact diameter, almost sure finiteness for unequal biases, and a Lean proof.
A four-dimensional recurrence reduces the question to nonvanishing of its slowest mode.
We rule out vanishing by showing that it would give a nonconstant rectifiable path in a level set of additive Brownian motion.
An independent first passage in the excursion decomposition gives two-sided bounds at each sufficiently large odd diameter.
We also prove the theorem in Lean~4, using a finite-scale argument and a comparison between different diameters.
\end{abstract}
\maketitle
""" + original[original.index(r'\sect{1.'):]
s=re.sub(r'\\sect\{[0-9]+\. ',r'\\section{',s).replace(r'\newpage','')
s=s.replace(r'\textbf{Theorem.}',r'\begin{theorem}').replace('Here $\\as$ denotes','\\end{theorem}\nHere $\\as$ denotes').replace(r'\textbf{Lemma.}',r'\begin{lemma}').replace(r'\textbf{Proof.}',r'\end{lemma}'+'\n'+r'\textbf{Proof.}')
s=s.replace("% MAP",Path("proof-map.tex").read_text())
s=s.replace('% SCOPE',Path("scope.tex").read_text())
s=s.replace(r'for either mark','for either mark')
s=s.replace(r'set $b=\beta$ or $0$',r'set $d=\beta$ or $0$').replace('h^{b-2}','h^{d-2}').replace('N^{(b-5)/2}','N^{(d-5)/2}').replace('h^{b-6}','h^{d-6}')
Path("corner.tex").write_text(s)
with tempfile.TemporaryDirectory() as d:
    for i in range(2):
        r=subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error','-output-directory='+d,'corner.tex'],capture_output=True,text=True)
        if r.returncode: print(r.stdout[-1200:]);raise SystemExit(1)
    print([x for x in r.stdout.splitlines() if any(y in x for y in ['Overfull','Warning','pages,'])])
    shutil.copy(Path(d)/'corner.pdf','corner.pdf')
