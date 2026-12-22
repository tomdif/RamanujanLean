"""Split chosen tail boxes of degree d into k equal pieces (in t0), each with fresh adaptive points.

    python3 split_boxes.py d k i1 i2 ...

Rewrites the boxes list of TailHP/Data{d}.lean (or Tail/ for d < 9) in place; prints the Python check of each
piece. Use when a box passes the Python ball check but fails the exact Lean checker."""
import sys, re
from fractions import Fraction as Fr
import proto
d = int(sys.argv[1]); k = int(sys.argv[2]); idx = set(int(a) for a in sys.argv[3:])
proto.adaptive = True
P = proto.Plist(d + 3)
NS = 'TailHP' if d >= 9 else 'Tail'
path = '../../RamanujanTau/JensenThreshold/%s/Data%d.lean' % (NS, d)
src = open(path).read()
rows = re.findall(r'  ⟨(\d+), (\d+), (\d+), (\d+), \[([^\]]*)\]⟩', src)
out = []
for i, (a, b, c, e, ps) in enumerate(rows):
    if i not in idx:
        out.append('  ⟨%s, %s, %s, %s, [%s]⟩' % (a, b, c, e, ps)); continue
    tlo, thi = Fr(int(a), int(b)), Fr(int(c), int(e))
    cuts = [thi - (thi - tlo) * j / k for j in range(k + 1)]
    for j in range(k):
        h, l = cuts[j], cuts[j + 1]
        ok, m, _ = proto.box(l, h, d, 3, None, P)
        pts = proto.last_pts
        print('box', i, 'piece', j, '[%.6f, %.6f]' % (float(l), float(h)), 'python ok' if ok else 'PYTHON FAIL', m)
        out.append('  ⟨%d, %d, %d, %d, [%s]⟩' % (l.numerator, l.denominator, h.numerator, h.denominator,
                   ', '.join('(%d, %d)' % (p.numerator, p.denominator) for p in pts)))
head = src[:src.index('def boxes%d' % d)]
tail = src[src.index(']\n\nend '):]
open(path, 'w').write(head + 'def boxes%d : List BoxD := [\n' % d + ',\n'.join(out) + tail[1:].replace('\n\nend', ']\n\nend', 1) if False else
                      head + 'def boxes%d : List BoxD := [\n' % d + ',\n'.join(out) + ']' + src[src.index('\n\nend '):])
print(len(rows), '->', len(out), 'boxes')
