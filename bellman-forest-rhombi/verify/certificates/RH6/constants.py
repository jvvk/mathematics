"""Rational and interval checks of constants used in text.
Analytic bounds on 0<=a<=.085 from sin x>=x-x^3/6 and
x^2/2-x^4/24<=1-cos x<=x^2/2.
"""
from flint import arb,ctx
ctx.prec=100
def q(x):return arb(str(x))
a=q('.085')
def J(x):return x*(1-(a*x)**2/6)
def K(x):return x*x/2*(1-(a*x)**2/12)
def tt(x):return (a*x/2).tan()/a
def upper(x):return x*x/2+tt(1+x)*x
def main():
 assert q('4.823')*arb.pi()/180 < a
 assert (a/2).tan()/a < q('.5005') and tt(2)<q('1.003')
 z=(q('3.003')/(3*q('2.003'))).sqrt()
 assert (1+z**3+q('3.003')*z*(1-z*z))/(2*(1-(a/2)**2/20))<q('1.21')
 assert q('1.21')*q('.78')**2/(1-(a/2)**2/20)<q('.75')
 assert q('3.003')/(2*(1-(a/2)**2/20))<q('1.51')
 assert (a/2)**2/60*6/(1-(a/2)**2/20)<q('.001')
 assert q('.75')-q('.755')*q('.001')-q('.01')>0
 # localization margins
 assert (a/2).tan()<q('.043') and (a/2).cos()>q('.999')
 assert q('.043')*q('.134')<q('.006')
 assert q('.225').tan()>q('2.64')*a and q('.375').tan()<q('.436')
 assert 1/(q('1.027')*q('.225').tan())<q('4.5')
 assert q('4.5')/q('.375').cos()**2<q('5.3')
 assert arb.pi()/2-2*q('.436').atan()+a<q('.9') and q('.9').cos()>q('.6')
 assert 2*q('.375').sin()<q('.74')
 assert (q('.74')+a**2*(q('5.3')+q('3.2')*q('4.5')))*q('1.001')+a**2*q('3.2')*q('.05')<q('.998')
 assert (q('.74')+a**2*(q('5.3')+q('3.2')*q('4.5')))*q('.006')+a**2*q('3.2')<q('.6')
 # cluster and slack
 assert upper(q('.396'))<q('.36') and 2*K(q('.604'))>q('.364')
 assert upper(q('.68'))<q('2.64')*J(q('.32'))
 assert upper(q('.75'))<q('4.1')*J(q('.25'))
 assert q('.9999')<1-a*a/80 and 1-a*a/12>q('.999')
 assert (1-(q('1.5')*a)**2/12).rsqrt()<q('1.001')
 assert q('1.001')*tt(q('1.5'))/q('.75')<q('1.006')
 assert q('3.018')*(q('.25')+q('.5')**4/4)-q('.25')<q('.56')
 v=(q('.56')/q('2.9997')).sqrt()
 assert q('.9999')*(1+v**3)-q('.56')*(1+v)>q('.27')
 assert q('.9999')*(2+v**3)-q('.56')*(2+v)>q('.70')
 assert q('.27')+q('2.68')-q('.9999')>q('2.003')-q('.56')+q('.47')
 # Lipschitz and derivative bounds
 assert tt(2)+q('.5')<q('1.6')
 assert 1/(2*a.cos()**2)<q('.504')
 assert (q('.998')+q('2.64')*a.cos()+a.cos()/2)*q('.13')>q('.504')
 assert 8*a.cos()*q('.065')>q('.504')
 assert K(q('.9'))+J(q('.9'))/2-q('.005')>q('.80')
 assert K(q('.25'))+q('2.64')*J(q('.25'))>q('.75')**2/2+tt(1)*q('.75')
 assert tt(q('1.09'))/q('1.09')<q('.501')
 assert q('.42')**2/2+tt(q('1.09'))*q('.42')<2*K(q('.58'))
 assert 2-q('.42')+tt(q('1.09'))<q('2.14')
 assert 2+2*(q('1.4')*a).cos()>q('3.985')
 assert 1-(q('1.4')*a)**2/12>q('.9988') and 1-a*a/12>q('.9993')
 assert q('.252')*(1/q('3.985')-q('.25'))<q('.0003')
 assert K(q('.552'))+J(q('.552'))/2>upper(q('.448'))
 assert (q('.9993')-2*q('.552')**2)/4>q('.0965')
 assert (K(q('1.33'))-(1+q('.604')**2)/2)/2>q('.0965')
 assert (1+a*a*q('.0965'))*tt(q('1.33'))<q('.67')
 assert (1+a*a*q('.51'))*tt(q('1.604'))<q('.82')
 assert q('.504')*q('.604')<q('.305')
 assert q('.504')**2/q('3.5')+q('.305')**2/q('1.8')<q('.9')-q('.67')
 assert q('.504')**2/q('3.5')+q('.305')**2/q('1.8')+q('.82')<1/(1/q('1.8')+1/q('3.5'))
 assert J(1)>q('.9985') and a.cos()/2>q('.498')
 assert q('2.64')*a.cos()+q('.998')>q('3.5')
 # counts and filter
 assert (K(1)-q('.625'))/(1+a.cos())>-q('.064')
 assert q('.064')**2/(2*q('.49'))<q('.005')
 assert 2*(q('1.07')*q('.08')**2+q('.005'))<q('.024')<q('.9999')/12
 assert 1-(q('1.604')*a)**2/12>q('.997') and 1+(q('1.604')*a).cos()>q('1.99')
 assert q('.997')*q('1.5')**2-1-q('.604')**2-(q('.997')*q('1.5'))**2/(4*(q('.997')/4+q('.98')))>0
 assert (q('1.26')*(4+1/q('.98'))).sqrt()<q('2.52') and q('1.13')**2>q('1.26')
 assert q('1.25')/q('.997')<q('1.26')
 assert (q('1.25')-q('.997'))/(2*q('1.99'))<q('.064')<2*K(q('.26'))
 assert 2*K(q('.68'))>q('.46')
 assert tt(1)*2<q('1.003') and (1/a.cos()-1)/(a*a)<q('.51')
 assert 2*K(1)>q('.996') and q('1.61')**2/2<q('1.31')
 assert (1-q('.9993')/2)/(1+(2*a).cos())<q('.26')
 assert q('.437')**2/2+tt(1)*q('.437')<2*K(q('.563'))
 assert 2*(q('1.07')*q('.063')**2+q('.005'))<q('.019')+q('.0001')
 assert 2*(q('1.07')*q('.063')**2+q('.064')**2/(2*q('.49')))<q('.9999')*q('.6')**3/12
 print('elementary bounds OK')
if __name__=='__main__':main()
