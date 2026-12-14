"""Independent quadrature of the driven cells, including the time derivative of the phase."""
from math import exp, pi, cos, sin, fsum
from itertools import accumulate
# Mollify the exact four tents on z in [-1,1] at resolution 1/4000.
N=4000
def kernel(i):
    return exp(-1/(1-(40*i/N)**2)) if abs(i)<N//40 else 0.
ks=[kernel(i) for i in range(-N//40,N//40+1)]
Z=fsum(ks)
cs=[0.]+list(accumulate(k/Z for k in ks))
def ramp(x):
    u=x+N//40
    if u<0: return 0.
    if u>=len(ks): return 1.
    return .5*(cs[u]+cs[u+1])
def tent_prime(x):
    return ramp(x+N//5)-2*ramp(x)+ramp(x-N//5)
def slope(x):
    return tent_prime(x-N//4)-tent_prime(x+N//4)-(tent_prime(x-3*N//4)-tent_prime(x+3*N//4))/3
def primitive(F):
    return [0.]+list(accumulate((a+b)/(2*N) for a,b in zip(F,F[1:])))
gp=[slope(j) for j in range(-N,N+1)]
g=primitive(gp)
dx=1/N
G=fsum(v*v for v in g)*dx
moment=fsum(v*(i-N)*dx for i,v in enumerate(g))*dx
assert G>1/500 and abs(moment)<1.e-12 and abs(g[-1])<1.e-12
def one(f,fp,fpp):
    dens=[1+f*h for h in gp]
    phiz=[-a/(2*r) for a,r in zip(g,dens)]
    phi=primitive(phiz)
    phis=primitive([-u*b/r for u,b,r in zip(phiz,gp,dens)])
    M=fsum(-r*(fpp*P+fp*fp*(P1+Py*Py)) for r,P,P1,Py in zip(dens,phi,phis,phiz))*dx
    vel=fsum(r*(fp*p)**2 for r,p in zip(dens,phiz))*dx
    assert abs(phi[-1])<1.e-12 and abs(phis[-1])<1.e-12
    return M,vel
e=1.e-7
w=1.e-5
ratios=[]
for j in range(64):
    th=2*pi*j/64
    a,b=e*cos(th),e*sin(th)
    m1,v1=one(a,-w*b,-w*w*a)
    m2,v2=one(b,w*a,-w*w*b)
    normalized=(m1+m2)/(G*e*e*w*w)
    assert normalized>1/12
    assert abs((v1+v2)/(G*e*e*w*w)-.25)<1.e-6
    ratios.append(normalized)
assert max(abs(v-.25) for v in ratios)<1.e-4
print("PASS 64 cell phases with amplitudes and frequency from the paper")
print("G %.10f, first moment %.3e"%(G,moment))
print("min and max mean D (density weighted, divided by G*eps^2*omega^2): %.8f %.8f"%(min(ratios),max(ratios)))
