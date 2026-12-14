"""Rational checks of inequalities in the manuscript. Standard library only."""
from fractions import Fraction as F
from math import factorial as fact
e=F(1,10**7)
w=F(1,10**5)
kappa=F(1,10**33)
G=F(1,500)
L=6
h=lambda y:7*y**2-8*y**3
assert [h(F(v)) for v in [0,F(7,12),1]]==[0,F(343,432),-1]
assert F(16,25)-F(4,9)==F(44,225)
assert 2*F(1,5)*F(3,40)**2>G
assert 192*e<=G/12
assert 8*L**2*e*w**2<=F(1,8)
assert 512*L**3*w**2<=G/24
assert 83*36+1<=3000
assert 3000*kappa<min(F(1,6),G*e**2*w**2/24)
assert 5*e*w**2+kappa**2<e/200
assert 16*w**2< F(2,81)
assert 48*e*w**2<2
assert 72*121*9//2==39204
d=F(18,19)
loss=39204*e*d**4/(1-d**2)
assert loss<F(4,100)
assert 2*5**2<=100
print("PASS rational margins for all three constructions")
print("line: D/(s*y) >= %s" % ((F(16,25)-F(4,9))/4))
print("cell: minimum coefficient on mean squared >= %.12g" % (G*e**2*w**2/24))
print("compact: boundary and mass cost coefficient <= %.12g" % (3000*kappa))
print("positive: all matched-channel intervals have total length <= %s (%.12g)"%(loss,loss))
