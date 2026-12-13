from p9engine import *
CASES = {0:(10,11),1:(10,12),3:(9,10,12,13),4:(9,12,13,17),6:(11,13,16,18),7:(11,14,15,16),11:(9,11,13,14,16),
 14:(10,11,12,16,18),16:(10,12,13,16,17),19:(11,12,15,16,17),22:(12,13,15,16,17),25:(9,10,12,13,16,18),
 28:(10,11,12,13,16,17),33:(9,10,11,12,13,14,18)}
if __name__ == "__main__":
  Fd = Field(1); m = 3
  for n, J in CASES.items():
    e0 = E(Fd, m, J, {}).c[0]
    L = {}
    for i in range(9, 19):
        if i in J: continue
        Y = {i: Ser(Fd, m, [Fd.el(0), Fd.el(1)])}
        c1 = E(Fd, m, J, Y).c[1]
        if c1 != 0: L[i] = int(str(c1)) if str(c1).isdigit() else str(c1)
    print(n, "const", e0, "L", L)
