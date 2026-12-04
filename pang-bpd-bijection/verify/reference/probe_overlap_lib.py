def is_fpf(w): return all(w[w[i]-1] == i+1 and w[i] != i+1 for i in range(len(w)))
def tile(T, c):
    L = T.get(c, [])
    if not L: return '.'
    if len(L) == 2: return '+'
    return {('U','U'):'|', ('R','R'):'-', ('U','R'):'r', ('R','U'):'j'}[(L[0][1], L[0][2])]
