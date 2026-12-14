"""Exact algebra for the line, radial inverse equation, frozen factorization and tail."""
import sympy as m
x,s,y,k,r,t,z = m.symbols('x s y k r t z', real=True)
z=m.Symbol('z',positive=True)
def check(expr):
    assert m.simplify(expr)==0,expr

# Differential identities for the primitive used in the phase
Y=1/(1+x**2)
h=lambda a:7*a**2-8*a**3
Q=-x*Y**4
rho=Y**2*(1+s*h(Y))
sx=s*m.diff(Y,x)/(4*(1+s*h(Y)))
check(m.diff(Q,x)-Y**2*h(Y))
check(-s*m.diff(rho,s)+2*m.diff(rho*sx,x))
check(m.diff(s/(1+s*h(y)),s)-1/(1+s*h(y))**2)
check(sx**2-s*s*x*x*Y**4/(4*(1+s*h(Y))**2))
print('PASS line: density primitive, continuity equation, phase derivatives and square')

A=m.Function('A')(t,x)
S=m.Function('S')(t,x)
E=m.Symbol('E',real=True)
dx=lambda a:m.diff(a,x)
dt=lambda a:m.diff(a,t)
W=m.exp(m.I*(S-E*t))
D=-dt(S)-dx(S)**2
V=E+dx(dx(A))/A+D
res=m.I*dt(W*A)+dx(dx(W*A))-V*W*A
cont=dt(A**2)+2*dx(A**2*dx(S))
check(res/W-m.I*cont/(2*A))
u=m.Function('u')(x)
check(dx(u)**2+V*u**2-(dx(u)-dx(A)/A*u)**2-(E+D)*u**2-dx(dx(A)/A*u**2))
v=m.Function('v')(x)
check(dx(A*v)**2+V*(A*v)**2-A**2*(dx(v)**2+(E+D)*v**2)-dx(A*dx(A)*v**2))
check(dt(A**2* S)-S*cont +A**2*D-A**2*dx(S)**2+2*dx(S*A**2*dx(S)))
print('PASS inverse Schrodinger equation, frozen square, endpoint term and local work identity')

# Verify both first-order equations for a general Pruefer phase, retaining its radius.
B,F,mom=m.symbols('B F mom', nonzero=True)
si,co=m.symbols('si co')
br=B*F/k*si*co
theta_r=k-F/k*si**2
check(br*si+B*co*theta_r-k*B*co)
check((k*br*co-k*B*si*theta_r)-(F-k**2)*B*si-F*B*si*(si**2+co**2-1))
L=m.Symbol('L',integer=True,positive=True)
w=L/(2*L+1)*z**(L+1)+(L+1)/(2*L+1)*z**(-L)
check(m.diff(w,z,2)*z**2-L*(L+1)*w)
check(w.subs(z,1)-1)
check(m.diff(w,z).subs(z,1))
print('PASS Pruefer system and free centrifugal comparison at arbitrary angular momentum')
