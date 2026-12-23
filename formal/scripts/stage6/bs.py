import sys
sys.path.insert(0,'.')
from run import js, interp
from shapes import SHAPES
name=sys.argv[1]; backend=sys.argv[2]
f = js if backend=='js' else interp
lo, hi = 1, 10000   # find largest ok
if f(SHAPES[name], hi)=='ok': print(name, backend, '>=', hi); sys.exit()
while lo < hi:
    mid=(lo+hi+1)//2
    r=f(SHAPES[name], mid)
    if r=='ok': lo=mid
    else: hi=mid-1; last=r
print(name, backend, 'max ok =', lo, 'fail at', lo+1, ':', f(SHAPES[name], lo+1))
