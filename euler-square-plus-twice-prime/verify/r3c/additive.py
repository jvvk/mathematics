from experiment import *
M=512
J=128*M
n=np.arange(J)
g=lam(J)*np.exp(-n/M)
z=1/M-2j*pi*np.fft.fftfreq(J)
for q in (3,5,6,9,10,15,21):
    A=units(q)
    err=np.zeros(J)
    for a in A:
        S=np.fft.ifft(g*e(a*(n%q)/q))*J
        err+=abs(S-mu(q)/len(A)/z)**2
    # trapezoidal estimate at every positive grid length through 1/2
    b=np.arange(1,J//2+1)
    f=err[b]+err[-b]
    ratios=(err[0]+np.cumsum(f)-f/2)/(M*b*q*log(2*M)**2)
    assert 0.038<max(ratios)<0.087,(q,max(ratios))
    print(q,'max, h at max, h=1/M, h=1/2',max(ratios),b[np.argmax(ratios)]/J,ratios[127],ratios[-1])
