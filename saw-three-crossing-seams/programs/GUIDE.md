# Reproducing the three-crossing bound

Read proof.md for the mathematics, including the transfer rules. The
certificate consists of a positive integer vector and the parameters
shown in the output. The checker recomputes all the weights and checks
a strict inequality at every vector entry. There is no LP dependency.

## Full verification

Run sh replay.sh in the working folder. Use a C++17 compiler supporting
unsigned 128-bit integers and Python 3. Do not disable assertions. On
macOS the transfer uses Grand Central Dispatch with at most four chunks.
On other systems it uses the serial fallback. Allow several GB of memory
and several minutes. The program prints a directory at startup. To
resume an interrupted check, pass that directory to sh replay.sh.
Use a fresh directory whenever the arithmetic code changes. With
no argument a new directory is created, so no stored numerical results
are trusted. Temporary compilation files are directed inside the folder.

Two programs written in C++ implement integer transfers. triple.cpp
uses the basic word routines and Step constructor from round1/check.cpp.
kernel.cpp has its own state representation with explicit mate indices.
collect.py saves each width and rounding direction atomically. verify.py
implements the independent certificate test with Python integers.
It caches each strip evaluation separately keyed by the inputs. Progress
appears in tables/progress.log and computations/progress.log under the
replay directory. The final result is compared byte for byte against
the supplied certificate. The reference and one-column tests run last.

## Search and diagnostics

The search code is optional and the verifier never imports it. The
scripts estimate.py, project.py and forecast.py used NumPy for the
proposal. They estimate the bridge and partial-bridge vectors from
lower transfer tables only, optionally extrapolating the final width
as described in round2-notes.md. They then apply the strip routine
to trial populations. Least squares combines the successive powers
of K on V to approximately solve (1-K)U=V. The only input passed
from that search to the proof is a list of positive integers, in
bottom-gap-major order. Its normalisation can be changed because
verify.py determines a scaling factor. Intermediate numerical results
and diagnostic ratios carry no weight in the proof.

reference.py is an additional implementation for small widths that
sweeps all the way from one vertical extreme to the other and keeps
every terminal explicit. It approximates the sums with a large finite
padding. small.py uses exact single-column formulas. reflections.py
is an optional consistency test on the full cached transport data.
The files under exploratory/ are not needed by any proof or replay.

## Optional tests

For the sanitizer test of the compressed transfer and its transpose,
run the following in the project folder.

    export TMPDIR="$PWD"
    c++ -O2 -std=c++17 -fsanitize=address,undefined local.cpp -o local
    ./local

With the supplied cached data and a local executable named kernel,
these commands perform fast checks including the reversal identity.
The fast path trusts the saved transfer values.

    python3 -B reflections.py final trial.txt checked 17 9 8
    python3 -B reflections.py extended trial48.txt checked48 17 10 7

To repeat the numerical proposal from the data as they stood during
the search, use a separate directory containing a copy of extended/params
and t1-1 through t16-1 only, for example as follows after building kernel.

    mkdir proposal-input
    cp extended/params proposal-input/
    for w in $(seq 1 16); do cp "extended/t$w-1" proposal-input/; done
    OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B forecast.py proposal-input 17 10 proposal 7 6

The integer verifier does not require a reproducible numerical fit.
The supplied trial vector suffices.
