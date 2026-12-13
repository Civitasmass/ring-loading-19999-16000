"""Exact checks for the real affine implications and finite cases in report_r3e.md."""
from fractions import Fraction as F
from itertools import product

N, H, Q, h = 16000, 8000, 4000, 3999
T, eta, M = 1210, 23, 3997
q = Q - 4
budget, hs = T // 2, Q - T // 2
m, ell, w, Astar = 13, 141, 590, 1804
good = 91
D = F(Q, m)
Rstar = D + 3*T + 12
bits = (0, 1)
signs = (-1, 1)
jumps = (-1, 0, 1)
checks = 0


def check(test, detail=""):
    global checks
    if not test:
        raise AssertionError(detail)
    checks += 1


# An inequality is (linear form, strict), meaning form >= 0 or form > 0.
# Index 0 is the constant coefficient. Eliminate a variable by intersecting
# all its lower and upper half-lines, carrying strict endpoints exactly.
class Linear:
    def __init__(self, coeff):
        self.c = {i: F(x) for i, x in coeff.items() if x}

    def __neg__(self):
        return self * -1

    def __add__(self, other):
        c = self.c.copy()
        for i, x in form(other).c.items():
            c[i] = c.get(i, 0) + x
        return Linear(c)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, scale):
        return Linear({i: scale*x for i, x in self.c.items()})

    __rmul__ = __mul__

    def __truediv__(self, scale):
        return self * (F(1) / scale)

    def __ge__(self, other):
        return self - other, False

    def __gt__(self, other):
        return self - other, True

    def __le__(self, other):
        return other - self, False

    def __lt__(self, other):
        return other - self, True


def form(x):
    return x if isinstance(x, Linear) else Linear({0: x})


def variables(n):
    return [Linear({i: 1}) for i in range(1, n+1)]


def feasible(rows):
    active = []
    for row in rows:
        if isinstance(row, bool):
            if not row:
                return False
        else:
            active.append(row)
    while True:
        reduced = {}
        indices = set()
        for z, strict in active:
            lhs = sorted(i for i in z.c if i)
            if not lhs:
                v = z.c.get(0, 0)
                if v < 0 or (strict and v == 0):
                    return False
                continue
            indices.update(lhs)
            norm = abs(z.c[lhs[0]])
            key = tuple((i, z.c[i]/norm) for i in lhs)
            bound = (-z.c.get(0, 0)/norm, strict)
            if key not in reduced or bound > reduced[key][0]:
                reduced[key] = bound, z, strict
        if not indices:
            return True
        def cost(i):
            coeff = [z.c.get(i, 0) for _, z, _ in reduced.values()]
            return sum(v > 0 for v in coeff) * sum(v < 0 for v in coeff)
        i = min(indices, key=cost)
        active, low, high = [], [], []
        for _, z, strict in reduced.values():
            v = z.c.get(i, 0)
            if v:
                (low if v > 0 else high).append((z/abs(v), strict))
            else:
                active.append((z, strict))
        active.extend((a+b, s or t) for a, s in low for b, t in high)


def impossible(rows):
    check(not feasible(rows), "feasible counterexample")


def prove(rows, *claims):
    for claim in claims:
        if isinstance(claim, bool):
            check(claim)
        else:
            z, strict = claim
            impossible([*rows, (-z, not strict)])


def identity(z):
    check(not form(z).c)


def box(x, bound):
    return [x >= -bound, x <= bound]


def centered(t):
    return (t+Q) % H - Q


def test_loss(selected, label, test):
    # label is the sign of the suffix label, test the sign of its preimage target.
    return good if selected in (label,test) else ell


def cuts_and_joins():
    check(2*Q == H and 2*H == N and Q-h == 1)
    check(F(N+h, N) == F(19999, 16000) == F(5, 4)-F(1, N))
    S, total, cut, g1, g2, outer = variables(6)
    for wrapped in bits:
        new = total-cut-S if wrapped else S-cut
        identity(2*new - (total-2*cut) - (1-2*wrapped)*(2*S-total))
    identity(2*(total-S)-total + 2*S-total)
    for gaps in [(g1,), (g1, g2)]:
        shifts = [-outer-sum(gaps)]
        for g in gaps:
            shifts.append(shifts[-1]+2*g)
        identity(2*outer+shifts[0]+shifts[-1])
        for g, x, y in zip(gaps, shifts, shifts[1:]):
            identity(2*g+x-y)
        for ss in product(signs, repeat=len(gaps)+1):
            zs = (outer, *gaps)
            assumptions = [s*z >= 0 for s, z in zip(ss, zs)]
            bound = sum(s*z for s, z in zip(ss, zs))
            for shift in shifts:
                prove(assumptions, *box(shift, bound))

    u, v, p, z, old, new = variables(6)
    d, c = u+v, (u-v)/2
    base = [u >= 0, v >= 0, d <= N, *box(p, H), *box(z, H)]
    radius = (N-d)/2
    identity(c-radius-(u-H))
    identity(c+radius-(H-v))
    bias = radius-h
    band = [d > 2*h, d < N-2*h]
    prove(base+band, bias > 0, bias < 2, bias < radius)
    identity(bias-(Q+1-d/2))
    # A threshold anywhere in the overlap, including its two ends.
    for bit in bits:
        forward = [p <= H-v] if bit else [p >= u-H]
        backward = [z >= v-H] if bit else [z <= H-u]
        prove(base+forward, *box(p-u+bit*d,H))
        prove(base+backward, *box(z+u-bit*d,H))
    for fbit, bbit in product(bits, repeat=2):
        before, after = p-z-u+bbit*d, p-z-u+fbit*d
        identity(after-before-(fbit-bbit)*d)
        for b in (h, hs):
            for s in signs:
                impossible(base+[d <= 2*b, s*before > b, -s*after > b])
        if fbit == bbit:
            continue
        # Reflect the heights for down versus up, also swapping u and v.
        sign = fbit-bbit
        P, Z, C = sign*p, sign*z, sign*c
        first, second = sign*before, sign*after
        greedy = base+[P <= C, Z <= -C]
        prove(greedy, first <= radius, second >= -radius)
        for b in (h, hs):
            prove(greedy+[d >= N-2*b], first <= b, second >= -b)
        for la, mu in product(signs, repeat=2):
            rule = base+band+[P <= C+la*bias, Z <= -C+mu*bias]
            prove(rule, P >= -H, Z >= -H)
            identity(first-h - (P-C-Z-H+bias))
            identity(-second-h - (Z+C-P-H+bias))
            for x, y, a, fail in [(P-C, Z+H, la, first > h),
                                  (Z+C, P+H, mu, -second > h)]:
                if a < 0:
                    impossible(rule+[fail])
                else:
                    prove(rule+[fail], *box(x, bias), y >= 0, y < 2*bias)
    for a, s in product(bits, repeat=2):
        prove(base+[u+v >= N], (c-u+a*N) >= a*N-H, (c-u+a*N) <= a*N-H)
        impossible(box(z, H)+[(2*a-1)*(a*N-H+z) < 0])
        check(-a+(1-s)-a+s == 1-2*a)
    check(2*hs == H-T and N-2*hs == H+T)
    for b in (h, hs):
        impossible([old > b, old < N-b, new >= N-2*b, old-new > b])
        impossible([old > b, new <= 2*b, new-old > b])


def control():
    f, A, a, z, y, g, d, K, s, k = variables(10)
    r, R = 2-f, Q+1-f
    ref = [f > 0, f < 2, A >= 0, A < 2*f, a >= 2, a <= Q-2]
    identity(R-h-r)
    identity(h+R-H+f)
    # Last-step minimum and the cusp of Phi.
    for sign, branch in product(signs, bits):
        t = sign*z
        pre = ref+[t >= 0, t >= R if branch else t <= R]
        best = (2*branch-1)*(t-R)
        identity(sign*(z-sign*R)-(t-R))
        prove(pre, best >= 0, best <= t+R, h-best <= t-r, h-best <= H-f-t)
        identity(h-best-((H-f-t) if branch else (t-r)))
        impossible(pre+[t >= r,t <= H-f,h-best < 0])
    prove(ref, R+a < H, A+r < 4, H-a-A > 0,
          a+A-f >= a-2, H-a-A-r > Q-2, Q-2 >= a-2,
          a+2 <= N-(a+2))
    # Check both linear pieces of Phi at either ideal argument, with errors.
    for side, branch, sgn in product(bits, bits, signs):
        dist = H-z if side else z
        ideal = H-z if branch else z
        value = sgn*(ideal+y)
        conditions = [f > 0, f < 2, z >= 0, z <= H, dist <= Q, K >= 0,
                      *box(y, K), value >= 0]
        prove(conditions, value-r >= dist-K-2, H-f-value >= dist-K-2)
    # Each possible active cap, including ties with the own bound.
    for caps in [(form(Q-2),), (form(Q-5), q-2*r)]:
        for U in caps:
            active = ref+[U <= x for x in caps]
            prove(active, U >= Q-8, U <= Q-2)
            if len(caps) == 2:
                prove(active, U <= Q-5, U <= q-2*r)
            else:
                prove(active, a+A-U < 4)
            for capped in bits:
                pre = active + [a+A-f >= U if capped else a+A-f <= U]
                kappa = U if capped else a+A-f
                loss = (6 if len(caps) == 1 else 9) if capped else 4
                if capped:
                    prove(pre, a > Q-10)
                prove(pre, kappa >= a-6, kappa <= a+2, kappa <= a+A-f,
                      kappa <= H-a-A-r, kappa >= 0, a+A-kappa < loss-2)
                end = pre+box(y, H)+[y+H-A <= N-kappa]
                prove(end, a+y > -H+f, a+y-H <= loss-2)
                prove(pre+[g > kappa, g <= N-kappa, d >= 0, d <= N],
                      *box(g-d, N-kappa))
    prove(ref+[y > -r, y < r], q+y-r > q-2*r, H-f-q-y > q-2*r)
    prove(ref, a+A-(q-2*r) < 6, a+A-(Q-5) < 7)
    # Sharper inner projection. s is the reference starting offset.
    rr = ref+[s > -2,s < 2,a >= 10,a <= Q-10,k >= 0,k <= T]
    prove(rr, s-H+A < -r, a-s > 0, a-s < Q, a-s-4 < a-2)
    pre = rr+[H-A-s > H-f]
    prove(pre, s+A < f, s+4 > 2, s+A+4 < 6)
    for direction in signs:
        size = H+direction*k
        prove(pre+[g < size-a+s+4], g+size < N-a+2*k+s+4)
        prove(pre+[g > size+a-s-4,g+size <= N], a < 2*k+s+4, a < 2*k+6)
    prove(pre+[y+H-A <= N-a+2*k+s+4], a+y-H < 2*k+6)
    prove(pre+[a < 2*k+s+4,y <= H], a+y-H < 2*k+6)
    prove(pre+[g > a-2,g <= N-a+2*k+s+4,d >= 0,d <= N],
          *box(g-d,N-a+2*k+s+4))
    # The simultaneous rule includes coincident heights.
    g, G, K, J, dp, d = variables(6)
    impossible([dp >= 0, g > K, G > J, g+G+dp+d <= N,
                g+d > N-K, G+d > N-J])
    # An outward violation on the wrong side is temporary. In reflected
    # coordinates a positive label lies below its negative reference.
    uncontrolled = [K >= 0, K <= Q-5, g > N-K, d >= 0, d <= N]
    prove(uncontrolled+[d >= g], d-g < N-K)
    impossible(uncontrolled+[g <= 4])
    # A forced down below a forced up is excluded above. At most one
    # sign can have a violation on its outer side.
    for up, down in product(bits,repeat=2):
        if up and down:
            continue
        allowed = {sgn for sgn,risk in zip(signs,(down,up)) if not risk}
        check(len(allowed) >= 1)
        for sgn in allowed:
            check(not (up if sgn == 1 else down))
            for label, test, bit in product(signs,signs,bits):
                violation = up if bit else down
                own_input = bit == int(test < 0)
                returns = label != 2*bit-1
                if test_loss(sgn,label,test) == good:
                    check(not violation or own_input or returns)
    prove([g > K, g < N-K, d >= 0, d <= N], g-d < N-K, d-g < N-K)
    u, v, p, z = variables(4)
    legal = [u >= 0, v >= 0, u+v <= N, *box(p,H), *box(z,H), p <= z]
    prove(legal+[p-u >= -H, z+v <= H], *box(z-u,H), *box(p+v,H))
    prove(legal+[z-p > u+v], *box(z-u,H), *box(p+v,H))
    identity((z-u)-(p+v)-(z-p-u-v))
    # If a reference step is illegal for a point, the steps point inward.
    prove(legal+[p-u < -H], *box(p+v, H))
    prove(legal+[z+v > H], *box(z-u, H))
    # Arbitrary ordered heights, including ties. U and V are the last
    # forced up and first forced down, using -H-1 and H+1 if absent.
    U,V,p,z = variables(4)
    rule = [U < V, *box(p,H), *box(z,H), p <= z]
    def cases(height):
        return [(1,[height <= U]), (1,[height > U,height < V,height < 0]),
                (0,[height >= V]), (0,[height < V,height > U,height >= 0])]
    for bit,region in cases(p):
        if bit:
            prove(rule+region, p < V)
            prove(rule+region+[p >= 0], U >= p, U > -H-1)
        else:
            prove(rule+region, p > U)
            prove(rule+region+[p < 0], V <= p, V < H+1)
        for other,zone in cases(z):
            if bit < other:
                impossible(rule+region+zone)
            if bit != other:
                impossible(rule+region+zone+[z <= p])
    # Initial and propagated bounds in (5), also for two forward paths.
    sep,dist,L,g,d = variables(5)
    for r0,cond in [(sep,[sep <= Q]),(H-sep,[sep >= Q])]:
        prove([sep >= 0,sep <= H,L >= 4]+cond, sep > r0-L, sep < N-r0+L)
    prove([g > dist,g < N-dist,d >= 0,d <= N],*box(g-d,N-dist),
          g-d < N-dist,d-g < N-dist)


def projection():
    k, u, p, z, a, g, distance, s = variables(8)
    for sign, L in product(signs, (4, 6, 9)):
        d = H+sign*k
        W, v = H+k, d-u
        base = [k >= 0, k <= T, u >= 0, v >= 0]
        allowance = 2*k+L+2
        outward = base+[a >= 2, a <= Q-2, g >= 0, g+d <= N]
        for order in signs:
            branch = outward+[order*(g-d) > a-L-2]
            prove(branch, g+d <= N-a+allowance)
            if order == 1:
                prove(branch, a < L+2-2*sign*k)
            if sign == -1 and L == 6:
                prove(branch+[k >= 20, a >= Q-2], g+d <= N-a-32)
        prove(base, allowance+4+2 <= 2*k+L+8)
        limit = N-a+allowance
        next_d = variables(9)[8]
        prove(base+[g > a-2,g <= limit,next_d >= 0,next_d <= N],
              *box(g-next_d,limit))
        if L == 6:
            continue
        pos = k if sign == 1 else form(0)
        for p0, extra in [(u-H, [u >= H]), (form(0), [u <= H, v <= H]),
                          (H-v, [v >= H])]:
            cases = base+extra
            lo, hi = (p0-u, p0+v) if sign == 1 else (-H+v, H-u)
            identity(hi-lo-W)
            prove(cases, *box(p0, pos), p0 >= u-H, p0 <= H-v)
            for bit in bits:
                x = p-u+bit*d
                pre = cases+box(p, H)+([p <= p0] if bit else [p >= p0])
                prove(pre, x >= lo, x <= hi, *box(x, H))
                identity(x+u-bit*d-p)
                for j in bits:
                    identity(x+(j-bit)*d-(p-u+j*d))
        opp = base+[distance >= 0, distance <= Q, s >= 0,
                    s > distance-L, s < N-distance+L]
        for order in signs:
            diff = order*(s-d)
            case = opp+[diff >= 0, diff > distance-L]
            prove(case, diff < W-distance+L)
            prove(case+[s <= H+pos], s < W-distance+L)
        prove(base+[s >= 0, s <= N], *box(s-d,W))
        prove(base+[sign*k > -20], *box(2*(W-d),80))


def lifting():
    k, delta, s, t, r = variables(5)
    W = H+k
    base = [k >= 0, k <= T]
    for L in (4, 9):
        b, P = k/2+L, (8 if L == 4 else 17)
        prove(base, W/2-Q//2-b >= 1991, W-3*Q//2-4*b >= 754)
        # Distances from the opposite midpoint and the no-wrap test.
        cross = base+[delta >= 0, delta <= Q, r >= Q-delta-L,
                      r <= W-Q+delta+L]
        prove(cross, *box(r-W/2, delta+b))
        impossible(base+[delta >= 0, delta <= Q//2, r <= Q+3*b,
                         r >= W-delta-b])
        # Bounds on real lifts from the opposite midpoints and on same
        # and different half increments, after unwrapping.
        x,y,z,dx,dy = variables(10)[5:]
        prove(base+box(x,Q//2-2+b)+box(y,b)+box(z,Q//2-2+b),
              *box(x+y+z,Q+3*b))
        prove(base+[delta >= 0]+box(x,delta+b)+box(y,b)+box(z,b),
              *box(x+y,delta+2*b),*box(x+y+z,delta+3*b))
        for err in (b,2*b):
            prove(base+[dx >= 0,dy >= 0,dx+dy <= D]+box(x,dx+err)+box(y,dy+err),
                  *box(x-y,D+4*b))
        prove(base+[s >= 0, s < t, t <= Q, t-s > Q//2],
              s < Q//2, t > Q//2, Q//2-s+b+t-Q//2+b <= t-s+2*b)
        B = delta-2*k-P
        prove(base+[delta <= Q], B <= Q-L, W-B >= Q+k+L)
        for direction in signs:
            # If a projected difference and its lift are distinct, their
            # absolute difference is at least one period.
            prove(base+[B > 0,*box(y,B),direction*(x-y) >= W,
                        direction*y > -B], direction*x > W-B)
        # Test all four orders of the two projected endpoint pairs.
        a0, a1, b0, b1, k2, B2 = variables(6)
        W2 = H+k2
        points = [k2 >= 0, k2 <= T, B2 > 0, B2 <= Q-L]
        for x in (a0,a1,b0,b1):
            points.extend([x >= 0, x <= W2])
        for i,j,u,v in product(signs, repeat=4):
            impossible(points+[i*(a1-a0) > W2-B2, j*(b1-b0) > W2-B2,
                               u*(a0-b0) >= Q-L, u*(a0-b0) <= Q+k2+L,
                               v*(a1-b1) >= Q-L, v*(a1-b1) <= Q+k2+L])
    b = k/2+9
    B0, B1 = Q-4-2*k-17, Q-D-2*k-8
    prove(base, B0-2*b >= 331, B0+B1-D-4*b >= F(775,13),
          B1 > 0, Q//2 > D, D >= 20)
    for same in bits:
        gap = D + (4 if same else 2)*b
        impossible(base+[s >= B0, t <= -B1, s-t <= gap])
    prove(base, W/2-(1+b) >= 331, W-(Q-4+2*b) >= 331, 331-80 == 251)
    # The inner crossing and the long arc from (21).
    b = k/2+4
    for_edge = base+[delta >= 0,delta <= D]
    identity(W/2-(Q-delta+3*b)-(delta+k/2-3*b))
    identity(W/2-(Q-delta-2*k-8)+b-(delta+3*k+12))
    prove(for_edge, delta+k/2-3*b >= -Rstar,
          W/2-(Q-delta-2*k-8)+b <= Rstar, delta+2*b <= Rstar)
    b = k/2+9
    prove(base+[delta >= 4,delta < Q,dx >= 0,dy >= 0,dx+dy <= delta-4]
          +box(x,dx+2*b)+box(y,dy+3*b), *box(x-y,delta-4+5*b))
    prove(base, W/2-(B0-(delta-4)-5*b) <= delta+5*k+65,
          delta+2*b <= delta+5*k+65)


def odd_cycles():
    check(M % 2 == 1 and M == Q-3 and q == 3996)
    check(2*(q-6) == H-20 and q-9-hs == 592)
    positive = [2]
    for p in range(Q-2, 3, -2):
        positive.extend((p, p-Q-1))
    negative = [-positive[1], -positive[0]] + [-x for x in positive[:1:-1]]
    for sign,word in zip((1,-1),(positive,negative)):
        check(len(word) == len(set(word)) == M)
        check(min(map(abs,word)) == 2 and max(map(abs,word)) == Q-2)
        start, end = (2,Q-2) if sign == 1 else (2-Q,-2)
        wraps = 0
        for j,(t,v) in enumerate(zip(word,word[1:]+word[:1])):
            step = (v-t)%H
            if t*v > 0:
                check(j == 0 and (t,v) == (start,end) and step == q)
            else:
                check(j != 0 and step == Q-1 and abs(abs(t)+abs(v)-Q) == 1)
                check(2*min(abs(t),abs(v)) <= Q+1)
                check(abs(t % Q - v % Q) == 1)
            wraps += (t+step-v)//H
        check(wraps == (M-1)//2 and q+(M-1)*(Q-1) == wraps*H)
        check((M-1) % 2 == 0 and abs(centered(start+end)) == Q)
        for sigma in signs:
            check(sigma*wraps+M*int(sigma < 0) == (M-sigma)//2)
    # For the integer correction in (13), exclude both unbounded tails.
    k, u = variables(2)
    W = H+k
    remainder = [k >= 0, k <= T, u > 0, u < W]
    prove(remainder, u-3*W < -N, u+2*W > N)
    for n in (-2,-1,0,1):
        inc = u+n*W
        rows = remainder+box(inc,N)
        check(feasible(rows))
        direction, long = (1 if n >= 0 else -1), int(n in (1,-2))
        prove(rows, direction*inc > 0,
              direction*inc > W if long else direction*inc < W)
        check(n == long*direction - int(direction < 0))
    for i, j, a, b in product(bits, repeat=4):
        check(abs((j-i)-(b-a)) <= 2 and abs(i-a) <= 1)
    choices = [(s,t) for s,t in product(jumps, repeat=2)
               if (M-1)//2+s == (M+1)//2+t]
    check(set(choices) == {(1,0),(0,-1)})
    for first, second in product(choices, repeat=2):
        if first[0] == second[0] == 1:
            impossible([u > 0, k < 0, u <= k])
        else:
            check(-1 in (first[1],second[1]))
    # Short-side exclusion for all real splits, including equality at 20.
    d, s, p, z, u = variables(5)
    short = [d >= H-T, d <= H-20, s > q-6]
    impossible(short+[d-s > q-6])
    prove(short+[s-d > q-6, p-z >= s, *box(p,H), *box(z,H)],
          z < -Q+T+10, p > Q-T-10)
    same = short+[s < Q+T+10]
    prove(same, s < d, d-s < q-6)
    for a in signs:
        rows = same+[p-z >= s, *box(p,H), *box(z,H), u >= 0, u <= d]
        if a < 0:
            prove(rows+[p < 0], p+d-u <= H, z+d-u <= H)
            prove(rows+[p-u < -H], u > s)
        else:
            prove(rows+[z > 0], p-u >= -H, z-u >= -H)
            prove(rows+[z+d-u > H], d-u > s)
    impossible(short+[u > q-6, d-u > q-6])
    check(H-2*T-Q-10 == 1570 and Q-2-2*T-8 == 1570 and 40-8 == 32)


def long_edges():
    k, p, z, y, g, kap, u, a = variables(8)
    for sign in signs:
        d, s = H+sign*k, p-z
        v = d-u
        case = [k >= 0, k <= T, u >= 0, v >= 0, s > H+k, *box(p,H), *box(z,H)]
        prove(case, p > k, z < -k, p > u-H)
        forced = case+[y >= p, y+g+v <= H, g+d > N-kap, kap <= Q-5]
        prove(forced, y < u-H+kap, s-d < kap-v, s-d < Q-5)
        high_small = forced+[s-d > q-9, kap <= a+2, a <= Q-2]
        prove(high_small, p > sign*k+q-9, kap > q-9,
              a > q-11, a-2 > q-13, a+2 <= Q, y-p < 8, y-p < a-2-9)
        impossible(case+[s-d > Q-10, g+s <= N, g+d > N-kap, 2*kap <= Q+1+4])
        impossible(forced+[s-d > Q-5])
    check(Q-10-F(Q+1,2)-2 == F(3975,2) and q-13-9-8 == 3966)
    k, s, p, z, positive, large = variables(6)
    d = H+k
    stop = [k > eta, k <= T]
    for dist in (Q-1,Q):
        opposite = stop+[s < N-dist+4, s > dist-4]
        impossible(opposite+[s-d > dist-9])
        prove(opposite+[d-s > dist-9], s < d-dist+9)
    prove(stop+[s < N-q+9], s-d < q-6)
    check(eta-(2+9+4) == 8 and eta-(8+9+6) == 0)
    dual = stop+[p-z > d+q-2*k-17, z-large > -(d-Q+9), positive-p > Q-4]
    prove(dual, positive-large > 3*Q-2*k-34, positive-large > d)
    check(Q-3*T-34 == 336 and N-Q-H-T == 2790)
    prove(stop+[p-positive > 0, p-positive < d-Q+9],
          *box(p-positive, d), *box(p-positive-d, d), d < N-Q)
    # Both the immediate endpoint and any tail use the same gap invariant.
    f, xi, Y, g, d = variables(5)
    r = 2-f
    base = [f > 0, f < 2, xi > -f, xi <= 2]
    Sn = H-2+xi
    for a,b in [(xi-r,-f-xi), (-f-xi,xi-r)]:
        L = Q+a
        branch = base+[a <= b]
        prove(branch, L >= Q-4, L <= Q, H+T < N-L, 2*f+r < 4)
        prove(branch+[g > L, g < N-L, d >= 0, d <= N], g-d < N-L, d-g < N-L)
        prove(branch+[Sn-Y < N-L], Y > -Q-6)
        identity(Sn-N+L-(-Q-2+xi+a))
        prove(branch, -Q-2+xi+a > -Q-6)
    last = base+box(Y,H)+[Y > -Q-6]
    t = -Q+2
    impossible(last+[t+Y > H-f])
    prove(last+[t+Y < -H+f], Y < -Q-2+f, 2-Y > Q+4-f, 2-Y < Q+8,
          2-Y-r > q-6, H-f-(2-Y) > q-6)
    prove(last+[Y+t < r, Y+t > -r], Y-2-r > q-4, H-f-(Y-2) > q-4)


def inversion():
    k, a, b, mid, s, offset, Z, y = variables(8)
    radius = k/2+4
    Ez = k+4+2*radius+k/4
    base = [k >= 0, k <= eta]
    prove(base, H+k-2*(Q-20)-4*radius >= 1)
    anchored = base+[a-b >= Q-20-2*k-8, s >= 10, s <= Q-10,
                     *box(mid-a,s-10+2*radius), *box(mid-b,Q-10-s+2*radius)]
    lo, hi = a+10-2*radius, b+Q-10+2*radius
    prove(anchored, mid+s >= lo, mid+s <= hi, hi-lo <= 2*k+8+4*radius)
    # The leftover scale term has width k*(Q-20)/(H+k) <= k/2.
    prove(base, k*(Q-20) <= k*H/2, 2*k+8+4*radius+k/2 <= 2*Ez,
          Ez+k <= F(347,4), Ez+k+2*k+8 <= F(563,4), Ez+k+2*k+8 < ell)
    check(142-F(347,4) == F(221,4) and ell-F(563,4) == F(1,4))
    prove(base, Ez+k+4 <= F(363,4), Ez+k+4 < good)
    check(good-F(363,4) == F(1,4))
    # m0 accounts for the displacement between the fixed comparison
    # height and this particular prefix's own ideal test.
    gap, mismatch, m0 = variables(11)[8:]
    joins = base+[m0 >= 0, mismatch <= Ez+k+m0,
                  gap+mismatch > Q-(2*k+8)]
    prove(joins, gap > Q-ell-m0)
    prove(joins+[m0+ell <= budget], gap > hs)
    prove(base+[m0 >= 0, mismatch <= Ez+k+m0, gap+mismatch > Q-4],
          gap > Q-good-m0)
    for sign in signs:
        # y>0 uses j=0, y<0 uses j=1. Rule out all lower and all higher j.
        j = int(sign < 0)
        values = base+[Z >= 0, Z <= H, *box(offset,k), sign*y >= 142, sign*y <= H-142]
        prove(values, Z+offset-y > (j-1)*H+Ez, Z+offset-y < (j+1)*H-Ez)
        prove(values+box(Z+offset-y-j*H, Ez)+box(s,k),
              *box(Z+offset-j*H+s-y, Ez+k), *box(Z+offset-j*H+s, H))
    # Bilinear preimage errors are affine separately in k and Z. The extrema
    # on the rectangle occur at the four corners for each sign and preimage.
    for k,Z,sgn in product((0,eta),(0,H),signs):
        d = H+sgn*k
        W = H+k
        for p0 in ([-k,k] if sgn == 1 else [0]):
            l = F(W*Z,H) + (p0 if sgn == 1 else -k)
            diff = (l-Z-p0,l-d-Z-p0+H)
            expected = (F(k*Z,H), F(k*Z,H)-k)
            check(diff == (expected if sgn == 1 else expected[::-1]))
            check(max(map(abs,diff)) <= k)
    # C - theta0 is a multiple of 1/13. Exhaust its classes mod D.
    check(D-164-142 == F(22,13) and 142+F(1,m)+21 <= 164 and 20 < 21 < D-20)
    for residue in range(Q):
        phases = [residue, (residue-21*m) % Q]
        safe = [i for i in phases if min(i,Q-i) >= 10*m]
        check(len(safe) >= 1)
        # Integer mesh units, period H*m. Antipodal labels have opposite signs.
        labels = [((safe[0]+i*Q+Q*m) % (H*m))-Q*m for i in range(2*m)]
        check(len(set(labels)) == 2*m and all(10*m <= abs(t) <= (Q-10)*m for t in labels))
        check(all(abs(labels[i]-labels[i+m]) == Q*m for i in range(m)))
    for theta in (142,164):
        heights = sorted([theta+j*D-v for j in range(m) for v in (0,Q)], reverse=True)
        for i, B in enumerate(heights):
            C = heights[(i+1) % (2*m)]
            check((B-C)%H == D and 142 <= abs(B) <= Q-142)
            check(all(142 <= abs(B+s*Q) <= H-142 for s in signs))
            check(abs(B-heights[(i+m)%(2*m)]) == Q)
            for s in signs:
                check((B+s*Q-heights[(i+m)%(2*m)])%H == 0)
            if i == 2*m-1:
                check(abs(B+Q-(C-Q)) == D)
            else:
                check(B-C == D)


def flags_and_gaps():
    # Reflect the label to positive B. Exhaust both signs of both exclusions.
    A, z, v, x, y = variables(5)
    base = [A >= 142, A <= Q-142, *box(z,H)]
    for l,u in product(signs, repeat=2):
        case = base+[l*(z-A+Q) > Q-ell, u*(z-A-Q) > Q-ell]
        if (l,u) == (1,-1):
            prove(case, *box(z-A,ell), z > 0)
        elif (l,u) == (-1,-1):
            prove(case, z < 0, z+H >= 0, z+H <= A+ell)
        else:
            impossible(case)
    for side, outer, test in product(signs,bits,signs):
        choices = [*box(z-A,ell)] if not outer else [z >= -H,z <= -H+A+ell]
        positive = (test < 0) if not outer else (side < 0)
        diff = side*z-(side*A+test*Q)
        prove(base+choices, (1 if positive else -1)*diff >= Q-ell,
              (1-2*outer)*z > 0)
        prove(base+choices+[A > Q-D], (1-2*outer)*z > D/2)
    for side, selected, suffix in product(signs,repeat=3):
        li = test_loss(selected,suffix,-side)
        ideal = side*(-H+A)
        identity(ideal-(side*(A-Q)-side*Q))
        actual = side*(-H+x)
        # Lower test for B>0, upper test for B<0.
        prove(base+[x >= 0,x <= A+ell, -side*(actual-side*(A-Q)) > Q-li],
              x < A+li)
    check(Q-D-ell > D/2)
    for left,right in product(bits,repeat=2):
        B = Q-A
        cond = base+([z >= -H,z <= -H+A+ell] if left else box(z-A,ell))
        cond += [v <= H,v >= H-B-ell] if right else box(v+B,ell)
        prove(cond, (1-2*int(left or right))*(z-v) >= Q-2*ell)
    # Absolute-value signs and the minimizing direction in the two-outer test.
    B = Q-A
    for i,j,pick in product(signs, signs, bits):
        diffs = (i*(A-x),j*(B-y))
        small = diffs[pick]
        l0 = Q-ell-small
        rows = [A >= 142, A <= Q-142, x >= 0, y >= 0, x <= A+ell, y <= B+ell,
                diffs[0] >= 0, diffs[1] >= 0, small <= diffs[1-pick]]
        prove(rows, l0 >= Q//2-ell, l0 <= Q, H+T < N-l0)
        prove(rows+[x+y > l0], l0 >= Q-2*ell, x > A-3*ell, y > B-3*ell)
        # x = beta for the near-zero point, y for its partner.
        for li,lj in [(ell,good),(good,ell),(good,good)]:
            directed = Q-lj-diffs[0]
            sharp = rows+[x <= A+li]
            prove(sharp, directed >= 1, directed <= Q, H+T < N-directed)
            prove(sharp+[x+y > directed], *box(y-B,lj+2*li))
    check(Q//2-ell == 1859 and budget-2*ell == 323)
    check(budget-D/2-11-439 == F(15,13) and Q-4*ell-D-50 == F(40018,13))


def auxiliary():
    # Offset at the inserted point. All possible mesh remainders mod Q.
    check(-11+F(1,m)+21 < 11 and 20 < 21 < Q-20)
    for residue in range(Q*m):
        check(any(10*m <= i <= (Q-10)*m for i in
                  (residue,(residue-21*m) % (Q*m))))
    theta, a, b, p, n, B, z = variables(7)
    cut = [theta >= 142, theta <= 164, *box(B,50), *box(b-(Q+theta),3*ell),
           *box(a-(-Q+theta-D),3*ell), p <= -H+theta+ell, n >= H-(D-theta)-ell]
    prove(cut, B < theta, B > theta-D, b > p, a < n, Q-50 >= 142, Q+50 <= H-142)
    # p,n and the new label may have arbitrary and even identical signs.
    # Only the suffix sign within each exact antipodal pair must flip.
    for selected, sp, sn, star in product(signs,repeat=4):
        shift = 25*selected
        target = theta-D/2+shift
        selection = [theta >= 142, theta <= 164, *box(B-target,11)]
        prove(selection, *box(B,50), theta-B <= D/2+11-shift,
              B-theta+D <= D/2+11+shift)
        eb = 2*test_loss(selected,sp,-1)+test_loss(selected,-sp,-1)
        ea = 2*test_loss(selected,sn,1)+test_loss(selected,-sn,1)
        plus,minus = test_loss(selected,star,1),test_loss(selected,star,-1)
        check(eb <= (373 if selected > 0 else 273))
        check(ea <= (273 if selected > 0 else 373))
        check(plus+eb-shift <= 439 and minus+ea+shift <= 439)
        positions = selection+box(b-(Q+theta),eb)+box(a-(-Q+theta-D),ea)
        prove(positions, *box(b-(Q+B),budget-plus-F(15,13)),
              *box(a-(-Q+B),budget-minus-F(15,13)))
    for i,j in product(signs,repeat=2):
        between = cut+[z > a,z < b,i*(z-B+Q) > Q-ell,j*(z-B-Q) > Q-ell]
        if (i,j) != (1,-1):
            impossible(between)
        else:
            check(feasible(between))
            prove(between, z > B-Q+D/2, z < B+Q-D/2)
    for i,j in product(bits,repeat=2):
        if i+(1-j) == 0:
            check((i,j) == (0,1))
    subedges = [[a for a,k,bs in local_options(change) if not k]
                for change in [(1,0),(0,1)]]
    check(subedges == [[-1],[-1]] and -2 not in jumps)


def jumps_and_localization():
    # Subtract (12) or (19) at successive comparisons. The reference
    # count cancels for a fixed partner, and varies in the paired case.
    K0,K1,P0,P1,a,b,c = variables(7)
    end_change = (K1-P1)-(K0-P0)+a-b
    identity(end_change-((K1-K0+a)-(P1-P0+b)))
    identity((K1-P0)-(K0-P0)+a-(K1-K0+a))
    identity((K1-P0)-(K0-P0)+c+a-c-(K1-K0+a))
    check(Q-4-Rstar == F(602,13) and 2*hs-Rstar == F(36924,13))
    check(w-D-2*ell == F(4,13) and budget-D/2-ell == F(4032,13))
    k, x, y, u, v = variables(5)
    W = H+k
    base = [k >= 0, k <= T]
    prove(base, 2*W-Rstar > W, W-Rstar > Q+k+4, H-w > Rstar)
    # A fixed partner of either endpoint, even for the two subedges at zero.
    for i, direction, last in product(jumps, signs, bits):
        start,end = (y,x) if last else (x,y)
        a = -i if last else i
        rows = base+[x >= 0,y >= 0,u >= 0,x <= W,y <= W,u <= W,
                     direction*(start-u) >= Q-4,direction*(start-u) <= Q+k+4]
        rows += box(y-x-i*W,Rstar)
        if direction+2*a not in signs:
            impossible(rows)
        else:
            prove(rows,(direction+2*a)*(end-u) > 0)
    # Positions x,y on one edge and u,v on the other, both measured from
    # the same left endpoint. Exhaust all antipodal orders and jump signs.
    pair = base+[x >= 0, y >= 0, u >= 0, v >= 0, x <= W, y <= W, u <= W, v <= W]
    for i,j,s,t in product(jumps,jumps,signs,signs):
        rows = pair+box(y-x-i*W,Rstar)+box(v-u-j*W,Rstar)
        rows += [s*(x-u) >= Q-4, s*(x-u) <= Q+k+4,
                 t*(y-v) >= Q-4, t*(y-v) <= Q+k+4]
        if i*j != 0 or (t-s)//2 != i-j:
            impossible(rows)
        else:
            new_sign = s+2*i
            if new_sign not in signs:
                impossible(rows)
            else:
                prove(rows, new_sign*(y-u) > 0)
    for i,s,t in product(jumps,signs,signs):
        if s == t:
            continue
        rows = base+box(y-x-i*W,Rstar)+[s*(x-u) > hs,t*(y-u) > hs]
        if i != (t-s)//2:
            impossible(rows)
        prove(rows+[s*(x-u) > Q-ell-D/2,t*(y-u) > Q-ell-D/2],
              t*(y-x) > H-w)
    # A down-above-up strong edge uses opposite ends of the input strip.
    cutoff = w-D+4
    check(cutoff > 20 and Astar == T+w+4 and Astar-3*cutoff-w-8 == F(4512,13))
    check(cutoff == F(3722,13) and Astar-2*w-4-D == F(4060,13))
    prove(base+[k <= cutoff], 3*k+w+8 <= Astar)
    check(2*w+4+D < Astar)
    # x,y are the higher and lower inputs in projected order, u the threshold.
    for sign,i,j in product(signs,bits,bits):
        pos = k if sign == 1 else form(0)
        d = H+sign*k
        rows = base+[sign*k > -20, *box(u,pos), *box(x,H), *box(y,H),
                     x-y+(i-j)*d > H-w, x-y < N-D+4,
                     x <= u if i else x >= u, y <= u if j else y >= u]
        if i < j:
            prove(rows,k < cutoff)
            continue
        check(feasible(rows))
        if i:
            prove(rows, x >= u-pos-w, x <= u)
        if not j:
            prove(rows, y >= u, y <= u+pos+w)
        if i == j:
            prove(rows, x >= -w if i else y <= w)
    for first,second,i,j in product(((1,1),(1,0),(0,0)), ((1,1),(1,0),(0,0)), signs, signs):
        if first[0] and second[0]:
            e1 = e2 = 1
            loss = T+w+4
        elif not first[1] and not second[1]:
            e1 = e2 = -1
            loss = T+w+4
        else:
            e1,e2 = (1 if first[0] else -1), (1 if second[0] else -1)
            loss = 2*w+4
        check(loss+abs(e1*i-e2*j)*D/2 <= Astar+(i != j)*D)
    check(D < H-w and 2*w+4+D < Astar)
    check(H-3*(Astar+D) == F(21644,13) and Q-Astar-2*D == F(20548,13))
    impossible([x <= 2*(Astar+D), H-x <= Astar+D])
    check(H-(Astar+2*D+4*T+65) == F(8783,13))
    prove(base, Astar+2*D+5*k+65 < W)
    # With contributions summing to at most -2, the lift increment
    # across both drops would have to be at least one period.
    prove(base+[x >= -W, y <= -2*W], x-y >= W)


def local_options(changes):
    # (23) for the local backward paths. Each returned entry contains
    # the jump, k and the separate entrance indicator changes.
    result = []
    for a in jumps:
        for bs in product(sorted({0,a}),repeat=len(changes)):
            ks = {c+a-b for c,b in zip(changes,bs)}
            if len(ks) == 1:
                result.append((a,ks.pop(),bs))
    return result


def tests(side,flag):
    if flag == 0:
        return (1,0)
    return (0,0) if side == 1 else (1,1)


def delta_tests(i,j,left,right):
    return tuple(b-a for a,b in zip(tests(i,left),tests(j,right)))


def cut_table():
    for side, left, right, partner in product(signs, bits, bits, bits):
        delta = delta_tests(side,side,left,right)
        first = (1-left)*(1-partner)
        last = (1-right)*(1-partner)
        contribution = side*(last-first)
        check(contribution == -side*(right-left)*(1-partner))
        for a,k,bs in local_options(delta):
            if left != right:
                check(a != 0 and any(bs))
            if not a:
                check(k == 0)
    remaining = set()
    for a,p,n,b,nearQ in product(bits, repeat=5):
        if nearQ and p != n:
            continue
        d0 = delta_tests(1,-1,p,n)
        check(d0 == (p,n))
        dQ = (1-a-b,)
        Fdiff = (1-(1-n)*(1-a))-(1-p)*(1-b)
        # Check the algebraic table, before other local exclusions.
        for zero_free in bits:
            if zero_free:
                if p != n:
                    continue
                k0,kQ = p,p-Fdiff
            else:
                kQ,k0 = 1-a-b,1-a-b+Fdiff
            if nearQ:
                inside = (a-p)*(1-p)+(b-n)*(1-p)
                formula = 1 if zero_free or not p else 3-2*(a+b)
            else:
                inside = (a-p)*(1-b)+(b-n)*(1-a)
                formula = 1-2*(1-a)*(1-b) if zero_free and p else 1-2*a*b
            check(inside+k0+kQ == formula)
        for (i,k0,bs),(j,kQ,cs) in product(local_options(d0),local_options(dQ)):
            if i*j or k0-kQ != Fdiff or (nearQ and any(bs)):
                continue
            if a*p*n*b and k0 == 0:
                continue
            if not i:
                check(k0 == p == n)
            if not j:
                check(kQ == 1-a-b)
            inside = ((1-p)*(a+b-2*p) if nearQ else
                      (a-p)*(1-b)+(b-n)*(1-a))
            if inside+k0+kQ != -1:
                continue
            check(not nearQ)
            remaining.add((a,p,n,b,k0))
    target = {(1,p,n,1,0) for p,n in product(bits,repeat=2) if not p*n}
    target.add((0,1,1,0,1))
    check(remaining == target)
    return remaining


def localized_patterns(remaining):
    # Enumerate every support interval of strong edges on the 26-cycle.
    # Within it enumerate all interior and zero-cut flag changes. The
    # Q-cut flags need not coincide, even when this cut lies outside the arc.
    size = 2*m
    zero, far = m-1, size-1
    width = int((Astar+D)//D)+1
    check(width == 7 and width*D <= Astar+2*D < (width+1)*D)
    supports = [set()] + [{(i+j)%size for j in range(n)}
                          for i in range(size) for n in range(1,width+1)]
    seen, kinds = set(), set()
    patterns = 0
    for support in supports:
        positions = sorted(support-{far})
        for mask, first in product(range(1 << len(positions)), bits):
            changes = {j for idx,j in enumerate(positions) if (mask >> idx) & 1}
            flags = [first]
            for i in range(far):
                flags.append(flags[-1] ^ int(i in changes))
            a,p,n,b = flags[0],flags[zero],flags[m],flags[far]
            inside = 0
            for i in changes-{zero}:
                opposite = (i+m)%size
                check(opposite not in support and flags[opposite] == flags[opposite+1])
                if far in support:
                    check(flags[opposite] == p == n)
                else:
                    check(flags[opposite] == (b if i < zero else a))
                side = 1 if i < zero else -1
                inside -= side*(flags[i+1]-flags[i])*(1-flags[opposite])
            check(inside == ((1-p)*(a+b-2*p) if far in support else
                             (a-p)*(1-b)+(b-n)*(1-a)))
            patterns += 1
            for O in bits:
                if (a,p,n,b,O) not in remaining or far in support:
                    continue
                kQ = O - (1-(1-n)*(1-a)-(1-p)*(1-b))
                if inside+O+kQ != -1:
                    continue
                seen.add((a,p,n,b,O))
                # Locate the maximal run of flag O touching zero.
                idx = zero if p == O else m
                check(flags[idx] == O)
                left = right = idx
                while flags[left-1] == O:
                    left -= 1
                while flags[right+1] == O:
                    right += 1
                drop1, drop2 = left-1, right
                check(drop1 <= zero <= drop2 and
                      set(range(drop1,drop2+1)) <= support)
                for i,change_index in ((drop1,0),(drop2,1)):
                    delta = delta_tests(1 if i <= zero else -1, 1 if i < zero else -1,
                                        flags[i],flags[i+1])
                    check(delta[change_index] == 1-2*O and delta[1-change_index] == 0)
                    k = O if i == zero else -O
                    options = [(jump,bs) for jump,c,bs in local_options(delta) if c == k]
                    expected = [-1,-1]
                    expected[change_index ^ O] = 0
                    check(options == [(-1,tuple(expected))])
                # A nonempty set of possible rises is required by the span proof.
                # Adjacent drops with no internal edge are already impossible.
                for rise in range(drop1+1,drop2):
                    k = O if rise == zero else 0
                    delta = delta_tests(1 if rise <= zero else -1,1 if rise < zero else -1,
                                        flags[rise],flags[rise+1])
                    check(delta == (k,k))
                    opt = [bs for jump,c,bs in local_options(delta) if c == k and jump == 1]
                    check(opt == [(1,1)])
                    if (drop2-drop1)*D <= Astar:
                        kinds.add(O)
                        check(min(rise-drop1,drop2-rise) <= 2)
    check(seen == remaining and kinds == {0,1})
    return patterns


def straddle():
    radius = 3*D/2
    check(6*D-Astar == F(548,13) and budget-radius-ell == F(32,13))
    check(radius < Q-ell and hs-T-w == 1595)
    # Lifted B arc avoids Q. Test every separation of two drops and every
    # intervening rise. Both choices of which boundary and which test occur.
    triples = 0
    for last in range(2, int(Astar//D)+1):
        for middle in range(1,last):
            for first in (0,last):
                if 2*abs(first-middle) > last:
                    continue
                for sign in signs:
                    ys = [sign*Q-i*D for i in (first,first+1,middle,middle+1)]
                    y = (min(ys)+max(ys))/2
                    check(all(abs(z-y) <= radius and ell+abs(z-y) < budget for z in ys))
                    triples += 1
    check(triples > 0)
    k, g, rl, rh, dl, dh = variables(6)
    W = H+k
    rows = [k >= 0, k <= T, rl >= 0, rh <= W, dl >= 0, dh <= W,
            rh-rl > H-w, dh-dl > H-w, g-rl > hs, rh-g > hs]
    check(feasible(rows))
    prove(rows, rl < w+k, dl < w+k, rh > W-w-k, dh > W-w-k,
          g > dl, dh > g)
    return triples


def main():
    # The elimination routine must distinguish open from closed half-lines.
    x,y = variables(2)
    check(feasible([x >= 0, y >= x, y <= 0]))
    impossible([x >= 0, y > x, y <= 0])
    cuts_and_joins()
    control()
    projection()
    lifting()
    odd_cycles()
    long_edges()
    inversion()
    flags_and_gaps()
    auxiliary()
    jumps_and_localization()
    remaining = cut_table()
    patterns = localized_patterns(remaining)
    triples = straddle()
    print("odd cycles 2 x", M, "| even labels", 2*m, "| cut cases", len(remaining))
    print("localized patterns", patterns, "| shared tests", triples)
    print("exit slack", ell-(F(21,4)*eta+20), "| auxiliary slack", budget-D/2-11-439,
          "| shared-test slack", budget-ell-3*D/2,
          "| straddle slack", hs-T-w)
    print("PASS", checks, "exact checks | epsilon =", F(1,N), "| bound =", F(N+h,N))


if __name__ == "__main__":
    main()
