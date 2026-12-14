"""Independent centered finite differences on the exact wave versus the analytic potential."""
from math import pi, exp, sqrt
from cmath import exp as cexp
from functools import lru_cache

def h(y):
    return y*y*(7-8*y)
def integrate(f,a,b,n=160):
    dx=(b-a)/n
    return dx/3*(f(a)+f(b)+sum((2 if j%2==0 else 4)*f(a+j*dx) for j in range(1,n)))

@lru_cache(maxsize=None)
def wave(t,x):
    y=1/(1+x*x)
    s=exp(-t)/4
    S=s/4*integrate(lambda z:1/(1+s*h(z)),0,y)
    return sqrt(2/pi*(1+s*h(y)))*y*cexp(1j*S)
def potential(t,x):
    s=exp(-t)/4
    y=1/(1+x*x)
    dy=-2*x*y*y
    ddy=8*x*x*y**3-2*y*y
    b=1+s*h(y)
    by=s*(14*y-24*y*y)
    byy=s*(14-48*y)
    V0=(1/y+by/(2*b))*ddy+(by/(y*b)+byy/(2*b)-by**2/(4*b*b))*dy*dy
    D=s/4*integrate(lambda z:1/(1+s*h(z))**2,0,y)-s*s*x*x*y**4/(4*b*b)
    assert D>=11*s*y/225
    return V0+D
def df(f,x,k):
    return (f(x-2*k)-8*f(x-k)+8*f(x+k)-f(x+2*k))/(12*k)
def ddf(f,x,k):
    return (-f(x-2*k)+16*f(x-k)-30*f(x)+16*f(x+k)-f(x+2*k))/(12*k*k)

def residual(t,x,k):
    return abs(1j*df(lambda z:wave(z,x),t,k)+ddf(lambda z:wave(t,z),x,k)-potential(t,x)*wave(t,x))

samples=[(t,x) for x in (0,.015,.23,-.31,.71,1.66,-2.3,5.6,20.,100.) for t in (0.,.1,.75,2.,8.,35.)]
errors=[max(residual(t,x,k) for t,x in samples) for k in (.016,.008,.004,.002)]
assert errors[-1]<4.e-8 and errors[-1]<.005*errors[0],errors
from math import cos
normerr=0
for t in (0.,.01,.8,3.,19.):
    s=exp(-t)/4
    # x=tan(z)
    normerr=max(normerr,abs(integrate(lambda z:2/pi*cos(z)**2*(1+s*h(cos(z)**2)),-pi/2,pi/2,800)-1))
assert normerr<1.e-12
print("PASS one-dimensional complex Schrodinger residual, 60 samples per step")
print("steps .016 .008 .004 .002; max error", " ".join("%.4e"%v for v in errors))
print("normalization error %.4e"%normerr)
