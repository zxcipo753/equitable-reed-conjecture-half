#!/usr/bin/env python3
"""Finite exact checks for main.tex. No reference files or external packages."""
import ast
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product, permutations
from pathlib import Path

counts = Counter()
controls = []


def check(test, label):
    if not test:
        raise RuntimeError(label)
    counts[label] += 1


def reject(label, false_claim):
    if false_claim or label in controls:
        raise RuntimeError("failed control " + label)
    controls.append(label)


def audit():
    safe = {"ast", "collections", "fractions", "functools", "itertools", "pathlib"}
    unsafe = {"eval", "exec", "compile", "__import__", "import_module", "getattr",
              "float", "complex", "__truediv__", "__rtruediv__", "truediv"}
    bad = [0, 0, 0, 0]
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
        bad[0] += isinstance(node, ast.Assert)
        if isinstance(node, ast.Constant):
            bad[1] += type(node.value).__name__ in {"float", "complex"}
        bad[2] += isinstance(node, ast.Div)
        if isinstance(node, ast.Import):
            bad[3] += any(a.name not in safe for a in node.names)
        if isinstance(node, ast.ImportFrom):
            bad[3] += node.module not in safe or node.level != 0
        if isinstance(node, ast.Name):
            bad[3] += node.id in unsafe
        if isinstance(node, ast.Attribute):
            bad[3] += node.attr in unsafe
        if isinstance(node, ast.alias):
            bad[3] += node.name in unsafe or node.asname in unsafe
    check(bad == [0]*4, "source")
    print("AST assertions / inexact literals / true division / unsafe calls or imports",
          "/".join(map(str, bad)))


def ceildiv(a, b):
    return -((-a)//b)


def ceilroot3(z):
    lo, hi = 0, 1 << ceildiv(z.bit_length(), 3)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3 >= z:
            hi = m
        else:
            lo = m
    return hi


def params(D):
    ell = (D-1).bit_length()
    check((1 << (ell-1)) < D <= (1 << ell), "ceiling logarithm")
    t = ceilroot3(D*D)
    check((t-1)**3 < D*D <= t**3, "cube root")
    return ell, (1 << 20)*t


def clock_checks(D, ell, s):
    T = ceildiv(2*D*ell, s)
    check((T-1)*s < 2*D*ell <= T*s <= 3*D*ell, "clock")
    check(D > (1 << 108) and D >= ell**12, "active scale")
    check(s**3 >= (1 << 60)*D**2 and s**2 >= (1 << 36)*D*ell**3,
          "reserves")
    check(T <= s and T*ell*(1 << 36)*ell <= 3*s, "path horizon")
    th, M = F(4096, s), F(1, 4096)
    check(F(1, D) <= th < 1 and th*s*M == 1, "opening")
    growth = F(3, (1 << 40)*ell)
    check(D*(T*ell*growth.denominator)**12 <= (s*growth.numerator)**12,
          "growing tilt")
    check(12*M+24*growth < F(1, 32) and
          F(1, 4)+2*M+F(1, 32) < 1, "prefix replacement")
    check(2*growth*384 <= F(ell-1, 2) and F(1, 96)-F(1, 384) >= 32*M,
          "rejection")
    err = F(10*D, D**6)
    check(2*th <= F(s, 1024*D) and 2*th+err <= F(s, 128*D)
          and err <= F(1, 2*D) and err <= F(ell, s), "menu rounding")
    p = F(s, (1 << 20)*D*ell)
    check(8*p*(T+1)+16*p*D*F(ell, s) <= F(1, 4096), "loss rate")
    delta = F(16*T*ell, s)
    check((1 << 30)*ell*delta <= 1 and p*s >= (1 << 16)*ell**2, "loss tails")
    check((F(2, 3)*F(1, 256)-F(1, 4096)) >= F(1, 1024) and
          F(2, 3)*F(1, 32)-F(1, 256) >= F(1, 128), "partition estimates")
    check(8*D**7+D+8*D**14*(T+1) <= D**18 and
          18*(4*D**36)**4 < 2**(256*ell), "table slack")
    L = ceildiv(16*ell*p.denominator, p.numerator)
    h0 = (1 << 31)*ceildiv(D*ell**3, s)
    check(L*s <= (1 << 25)*D*ell**2 and 40*L*ell <= h0 and
          (4*T+2)*2 <= D**(2*min(2, L)) and 1+D*(4*T+2) <= D**3,
          "replay cost")
    check(4*th*D <= F(h0, 16) and 960*ell <= h0 <= s//16, "weighted holes")
    b = 4*T+6
    check(12*ell+6 <= h0 and 2*b*ell*16 <= h0 and
          2*b*ell+1+4*ell+2*h0+8*h0 <= 12*h0, "rare exceptions")
    check(12*h0+2*b*ell+4*ell < 20*h0 and 40*ell < h0, "radius exponent")


def pool_checks(D, w, K, k, n, s, ell):
    r, m, eps = 32*s, k-32*s, F(1, D**20)
    beta, th = F(s, 100*D), F(4096, s)
    check(2*m >= D and k < 4*D and 2*(m-2*s)-(D-1) >= w+2*s,
          "local list slack")
    check(4*D*beta < F(m, 4) and beta*F(1, 2*m*(m-1))-eps >= F(1, D**4),
          "two names")
    q, rem = divmod(n, k)
    Q = ceildiv(n, k)
    check(q <= Q <= q+1 and q*(k-rem)+(q+1)*rem == n and
          (Q-1)*k < n <= k*Q, "large quotas")
    check(n >= D**24, "order proxy")
    unit = F(1, D**24)
    first = beta + 3*th + r*(F(1, k)+unit+eps) + 3*D*th*F(1, r)
    last = beta + eps + r*(F(1, k)+unit) + D*(3*th*F(1, r)+2*eps)
    check(max(first, last) <= F(100*s, D), "pool costs")
    check((3*th*F(1, r)+2*eps)*n < q and n-F(100*s*n, D)-K*Q >= F(s*n, D),
          "exchange margin")
    check(2*s*D**10 >= D**7*(D+2) and unit+(r*eps+F(1, D**80))*F(1, m)
          <= 3*eps, "stopping schedule")
    check(4*eps + F(1, D**80)+(D+1)*F(1, D**40)+9*r*eps < F(1, D**15),
          "final transfers")
    counts["active grid"] += 1


def parameters():
    for e in list(range(1, 132))+list(range(132, 263, 5)):
        for D in sorted({2**e-1, 2**e, 2**e+1}):
            if D < 2:
                continue
            ell, s = params(D)
            E = s << 18
            if s*(1 << 16) < D:
                clock_checks(D, ell, s)
            for w in {1, 2, D//2, D-1, D, max(1, D-2*E-2)}:
                K = ceildiv(D+w, 2)
                check(K == D-(D-w)//2, "midpoint")
                for k in {K+E, max(D, K+E), 4*D-1, 4*D}:
                    counts["grid"] += 1
                    if K+E <= k < 4*D:
                        # A smaller order stress-tests the arithmetic that only
                        # uses n>=D^24. Dependence radii are checked symbolically.
                        for n in (k*D**24, k*D**24+1, (D**24+1)*k-1):
                            pool_checks(D, w, K, k, n, s, ell)
    check(counts["active grid"] > 2800, "active coverage")
    for e in range(200, 321, 4):
        k = (1 << e)+1
        d = (3*k-1)//2
        ell, s = params(d+1)
        check(k >= ceildiv(d+3, 2)+(s << 18) and 2*d+1 == 3*k
              and d % 3 == 1, "asymptotic obstruction")
    for b, slack in product(range(1, 41), range(1, 33)):
        check(F(1, b+slack)+F(b-1, slack*(b+slack)) <= F(1, slack)
              and b+2*(slack//2) <= b+slack, "backward induction")
    for u in range(1, 200):
        for a in {1, u, max(1, u//2)}:
            A, j = 4*a, 1
            while A**j < 2*u:
                j += 1
            check(u*sum(F(1, A**(3*t)) for t in range(j, 2*j)) < 1 and
                  u*sum(A**t for t in range(2*j)) <= 32*u**4, "witness trees")


def size(mask):
    return bin(mask).count("1")


def bits(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask ^= z


def graph(n, edges):
    g = [0]*n
    for x, y in edges:
        if not (0 <= x < n and 0 <= y < n and x != y):
            raise ValueError("not simple")
        g[x] |= 1 << y
        g[y] |= 1 << x
    return tuple(g)


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield graph(n, [edges[i] for i in bits(mask)])


def full(g):
    return (1 << len(g))-1


def independent(g, X):
    return all(not (g[x] & X) for x in bits(X))


def clique(g, X):
    return all((g[x] | (1 << x)) & X == X for x in bits(X))


def invariants(g):
    hit = [0]*len(g)
    for S in range(1, 1 << len(g)):
        if clique(g, S):
            for i in bits(S):
                hit[i] = max(hit[i], size(S))
    delta_plus_one = 1+max(map(size, g))
    return delta_plus_one, max(hit), max((size(g[i])+2+w)//2 for i, w in enumerate(hit))


def quotas(n, k):
    q, u = divmod(n, k)
    return (q+1,)*u + (q,)*(k-u)


def valid(g, f, caps, complete=True):
    if len(f) != len(g) or any(c < -1 or c >= len(caps) for c in f):
        return False
    if complete and (-1 in f or sum(caps) != len(g)):
        return False
    return (all(f.count(i) <= b for i, b in enumerate(caps))
            and all(f[x] < 0 or all(f[y] != f[x] for y in bits(g[x]))
                    for x in range(len(g))))


def exact(g, caps):
    pool = [[] for _ in range(len(g))]
    wanted = set(caps)
    for S in range(1, 1 << len(g)):
        if size(S) in wanted and independent(g, S):
            pool[next(bits(S))].append((S, size(S)))

    @lru_cache(None)
    def run(left, needs):
        if not left:
            return () if not needs else None
        for S, t in pool[next(bits(left))]:
            if S & left == S and t in needs:
                sub = list(needs)
                sub.remove(t)
                ans = run(left ^ S, tuple(sub))
                if ans is not None:
                    return (S,)+ans
        return None

    out = run(full(g), tuple(sorted(t for t in caps if t)))
    if out is None:
        return False
    f = [-1]*len(g)
    unused = list(range(len(caps)))
    for S in out:
        i = next(i for i in unused if caps[i] == size(S))
        unused.remove(i)
        for x in bits(S):
            f[x] = i
    check(valid(g, f, caps), "exact witness")
    return True


def complement_fails(g, k):
    n = len(g)
    for S in range(1 << n):
        left, odd = full(g)^S, 0
        while left:
            todo = left & -left
            comp = 0
            while todo:
                b = todo & -todo
                todo ^= b
                if not left & b:
                    continue
                left ^= b
                comp |= b
                todo |= left & ~g[b.bit_length()-1]
            odd += size(comp) % 2
        if odd > 2*k-n+size(S):
            return True
    return False


def parts(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for tail in parts(n-i, i):
            yield (i,)+tail


def multipart_fail(n, k, d, w, local):
    for b in range(n):
        for u in parts(n-b):
            if (sum(t % 2 for t in u) > 2*k-n+b and len(u) <= w
                    and n-b-min(u) <= d and n-b-min(u)+1+len(u) <= 2*local):
                return True
    return False


def exchange_centres(g, U, I):
    sing = {v: 0 for v in bits(I)}
    insert = []
    for v in bits(U ^ I):
        nb = I & g[v]
        if not nb:
            insert.append(v)
        elif size(nb) == 1:
            sing[next(bits(nb))] |= 1 << v
    pairs = {}
    for x, S in sing.items():
        for i, j in combinations(bits(S), 2):
            if not g[i] & (1 << j):
                pairs[x] = (i, j)
                break
    return insert, pairs


def exchange_checks(g, K):
    for U in range(1 << len(g)):
        I = U
        while True:
            if independent(g, I):
                insert, pairs = exchange_centres(g, U, I)
                a = len(insert)+len(pairs)
                D = max(2, max(map(size, g))+1)
                check(2*size(U) <= 2*K*size(I)+(D+2)*a, "exchange inequality")
                for x, (i, j) in pairs.items():
                    J = (I ^ (1 << x)) | (1 << i) | (1 << j)
                    check(J & U == J and independent(g, J) and size(J) == size(I)+1,
                          "one for two")
            if not I:
                break
            I = (I-1) & U


def census():
    for n in range(1, 6):
        obs = set()
        for g in graphs(n):
            counts["labelled graphs"] += 1
            delta_plus_one, w, K = invariants(g)
            check(K <= ceildiv(delta_plus_one+w, 2), "local midpoint")
            exchange_checks(g, K)
            for k in range(1, n+2):
                cap = quotas(n, k)[::-1]
                ok = exact(g, cap)
                counts["exact graph palettes"] += 1
                if k >= delta_plus_one or k >= n:
                    check(ok, "large palette census")
                if k < n <= 2*k:
                    check(complement_fails(g, k) != ok, "odd component equivalence")
                    if not ok:
                        obs.add((k, delta_plus_one-1, w, K))
                if n <= 4:
                    brute = any(valid(g, f, cap) for f in product(range(k), repeat=n))
                    check(ok == brute, "assignment oracle")
        for k in range(ceildiv(n, 2), n):
            for d, w, L in product(range(n), range(1, n+1), range(1, n+1)):
                occurs = any(i == k and j <= d and h <= w and v <= L
                             for i, j, h, v in obs)
                check(occurs == multipart_fail(n, k, d, w, L), "upper bounds criterion")
    check(counts["labelled graphs"] == 1099, "census count")


CUT = {(0, 1)}
CYCLE = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}


def template(v, edges, dense=()):
    typ = [i for i, t in enumerate(v) for _ in range(t)]
    return graph(len(typ), [(i, j) for i, j in combinations(range(len(typ)), 2)
                            if (typ[i], typ[j]) in edges or typ[i] == typ[j] in dense])


def grouped(v, edges, k, dense=()):
    # Independent recursion on part multiplicities, without a divisibility test.
    caps = tuple(a for a in quotas(sum(v), k) if a)
    if max(caps) <= 1:
        return True

    @lru_cache(None)
    def visit(left, at):
        if at == len(caps):
            return not any(left)

        def gen(prefix, rem):
            i = len(prefix)
            if not rem:
                return visit(tuple(x-y for x, y in zip(left, prefix+(0,)*(len(v)-i))), at+1)
            if i >= len(v) or sum(left[i:]) < rem:
                return False
            lim = min(rem, left[i], 1 if i in dense else rem)
            if any(y and (j, i) in edges for j, y in enumerate(prefix)):
                lim = 0
            return any(gen(prefix+(z,), rem-z) for z in range(lim, -1, -1))
        return gen((), caps[at])
    return visit(v, 0)


def sums(n, k):
    q, r = divmod(n, k)
    return {j*q+b for j in range(k+1)
            for b in range(max(0, j-k+r), min(r, j)+1)}


def cut_ok(u, v, z, k):
    return bool(sums(u+v+z, k).intersection(range(u, u+z+1)))


def flow(rows, demands, caps):
    # Integer bipartite flow with alternating residual edges.
    left, right = list(demands), list(caps)
    m, k = len(left), len(right)
    f = [[0]*k for _ in left]
    while any(left):
        todo = [i for i, d in enumerate(left) if d]
        pred = {i: -1 for i in todo}
        end = -1
        for x in todo:
            if x >= m and right[x-m]:
                end = x
                break
            if x < m:
                out = [m+j for j in range(k) if f[x][j] < rows[x][j]]
            else:
                out = [i for i in range(m) if f[i][x-m]]
            for y in out:
                if y not in pred:
                    pred[y] = x
                    todo.append(y)
        if end < 0:
            return None
        right[end-m] -= 1
        while pred[end] != -1:
            y = pred[end]
            if y < m:
                f[y][end-m] += 1
            else:
                f[end][y-m] -= 1
                counts["flow reversals"] += 1
            end = y
        left[end] -= 1
    check(all(sum(row) == d for row, d in zip(f, demands)) and
          all(sum(row[j] for row in f) <= caps[j] for j in range(k))
          and all(0 <= f[i][j] <= rows[i][j] for i in range(m) for j in range(k)),
          "flow witness")
    return f


def cut_cliques(a, b, extra, k):
    caps = quotas(a+b+sum(extra), k)
    for mask in range(1 << k):
        rows = [tuple(t if (mask >> i) & 1 == side else 0 for i, t in enumerate(caps))
                for side in range(2)] + [(1,)*k for _ in extra]
        if flow(rows, (a, b)+extra, caps) is not None:
            return True
    return False


def removed_cut(a, shifts, w):
    edges = [(i, a+j) for i in range(a) for j in range(a) if (j-i) % a not in shifts]
    edges += [(i+2*a, j+2*a) for i in range(len(w)) for j in bits(w[i]) if i < j]
    return graph(2*a+len(w), edges)


def sidon(a, shifts):
    dif = [(x-y) % a for x, y in permutations(shifts, 2)]
    return len(dif) == len(set(dif)) and 0 not in dif and len(set(shifts)) == len(shifts)


def fixtures():
    for n in range(1, 53):
        for k in range(1, 28):
            allowed = {0}
            for b in quotas(n, k):
                allowed |= {x+b for x in allowed}
            check(allowed == sums(n, k), "subset sum")
    for d in range(1, 23):
        for z in range(4):
            n = d+1+z
            for k in range(1, n+2):
                check(grouped((1, d, z), CUT, k) == (k >= 2 and n//k <= 1+z),
                      "star")
        for k in range(1, 2*d+2):
            check(grouped((d, d), CUT, k) == cut_ok(d, d, 0, k), "balanced cut")
    for a, b, z in product(range(1, 8), range(1, 8), range(4)):
        for k in range(1, a+b+z+1):
            test = cut_ok(a, b, z, k)
            check(grouped((a, b, z), CUT, k) == test, "unequal cut")
            if a+b+z <= 8:
                check(exact(template((a, b, z), CUT), quotas(a+b+z, k)) == test,
                      "cut graph")
    for a, b, extra in product(range(1, 5), range(1, 5), [(2,), (3,), (2, 2)]):
        for k in range(2, 7):
            f = cut_cliques(a, b, extra, k)
            v = (a, b)+extra
            check(f == grouped(v, CUT, k, tuple(range(2, len(v)))), "clique cut")
            if sum(v) <= 9:
                check(f == exact(template(v, CUT, range(2, len(v))), quotas(sum(v), k)),
                      "clique graph")
    for t in range(1, 7):
        for k in range(1, 5*t+2):
            for dense in ((), tuple(range(5))):
                ok = grouped((t,)*5, CYCLE, k, dense)
                expected = (2*k >= 5*t) if dense else (k >= 4 or (k == 3 and t <= 2))
                check(ok == expected, "five cycle")
                if t <= 2:
                    g = template((t,)*5, CYCLE, dense)
                    check(exact(g, quotas(len(g), k)) == ok, "five cycle graph")
                    if dense:
                        check(invariants(g) == (3*t, 2*t, ceildiv(5*t, 2)), "sharpness")
    for v in product(range(1, 4), repeat=3):
        E = set(combinations(range(3), 2))
        for k in range(2, sum(v)+1):
            for dense in ((), (2,)):
                ok = grouped(v, E, k, dense)
                check(exact(template(v, E, dense), quotas(sum(v), k)) == ok,
                      "joined parts")
                if sum(v) % k == 0 and not dense:
                    check(ok == all(t % (sum(v)//k) == 0 for t in v), "Turan divisibility")
    for k in range(3, 40, 2):
        a = (3*k-1)//2
        check(not grouped((a, a, 1), CUT, k) and 2*a+1 == 3*k,
              "one extra vertex")
    for wsize in range(1, 8):
        for w in (graph(wsize, []), graph(wsize, combinations(range(wsize), 2)),
                  graph(wsize, [(i, i+1) for i in range(0, wsize-1, 2)])):
            alpha = max(size(S) for S in range(1 << len(w)) if independent(w, S))
            b, q = wsize-alpha, wsize+2
            shifts = [2**i for i in range(b)]
            k = 2*ceildiv(2**(b+1)+q, q)+1
            a = (k-1)*q//2+1
            g = removed_cut(a, shifts, w)
            miss = [((1 << a)-1) & ~(row >> a) for row in g[:a]]
            check(sidon(a, shifts) and all(size(t) == b for t in miss)
                  and all(size(t & u) <= 1 for t, u in combinations(miss, 2)),
                  "missing stars")
            d = max(map(size, g))
            check(d == a-b and 1+b+alpha < q and not cut_ok(a, a, len(w), k)
                  and len(g)-2*d == 3*q-6-2*alpha, "missing barrier")
    w = graph(2, [(0, 1)])
    check(not exact(removed_cut(5, [1], w), (4, 4, 4)), "deleted matching")
    for t in range(2, 6):
        g = graph(3*t, [(0, i) for i in range(1, 2*t)]
                  + list(combinations(range(2*t, 3*t), 2)))
        check(invariants(g) == (2*t, t, t+1) and exact(g, quotas(3*t, t+1)),
              "local separation")
    for a in (4, 5):
        clique_part = list(combinations(range(2), 2))
        g = graph(2*a+1, list(product(range(a), range(a, 2*a)))+clique_part)
        check(invariants(g) == (a+2, 3, ceildiv(a+5, 2)), "augmented cut")
    for mask in range(1 << 9):
        rows = [[(mask >> (3*i+j)) & 1 for j in range(3)] for i in range(3)]
        for b in ((1, 1, 1), (0, 2, 1), (2, 1, 0)):
            ok = flow(rows, (1, 1, 1), b) is not None
            check(ok == any(tuple(f.count(i) for i in range(3)) == b
                            and all(rows[i][j] for i, j in enumerate(f))
                            for f in product(range(3), repeat=3)), "flow assignment")



def moves(g, f, caps):
    for x, c in enumerate(f):
        if c != -1:
            continue
        for j, t in enumerate(caps):
            owners = [u for u, a in enumerate(f) if a == j]
            blockers = [u for u in owners if g[x] >> u & 1]
            if len(blockers) >= 2:
                continue
            if not blockers and len(owners) < t:
                out = list(f)
                out[x] = j
                yield ("fill", x, j, x), tuple(out)
            else:
                for y in blockers or owners:
                    out = list(f)
                    out[x], out[y] = j, -1
                    yield ("unique" if blockers else "jump", x, j, y), tuple(out)


def reach(g, start, caps):
    check(valid(g, start, caps, False), "capped input")
    queue, dist = [start], {start: 0}
    for f in queue:
        for (kind, x, j, y), new in moves(g, f, caps):
            check(valid(g, new, caps, False), "capped result")
            check(all(new.count(i) == f.count(i)+int(kind == "fill" and i == j)
                      for i in range(len(caps))), "capped totals")
            if kind == "jump":
                check(f.count(j) == caps[j] and not (g[x] >> y & 1),
                      "full class jump")
            if kind == "unique":
                check(sum(f[v] == j for v in bits(g[x])) == 1, "unique owner")
            counts[kind] += 1
            if new not in dist:
                queue.append(new)
                dist[new] = dist[f]+1
    return dist


def transfer(g, f, caps):
    f = list(f)
    while True:
        origins = [c for c, t in enumerate(caps) if f.count(c) > t]
        if not origins:
            return tuple(f)
        pred = {c: None for c in origins}
        for c in origins:
            if f.count(c) < caps[c]:
                length = 0
                while pred[c] is not None:
                    old, x = pred[c]
                    f[x] = c
                    c = old
                    length += 1
                counts["long transfer"] += int(length >= 2)
                break
            for v, d in enumerate(f):
                if d != c:
                    continue
                seen = {f[u] for u in bits(g[v])}
                for j in range(len(caps)):
                    if j not in pred and j not in seen:
                        origins.append(j)
                        pred[j] = (c, v)
        else:
            return None


def legal_path(g, f, path):
    if f[path[0]] != -1 or len(set(path)) != len(path):
        return False
    cols = [f[v] for v in path[1:]]
    if -1 in cols or len(set(cols)) != len(cols):
        return False
    return all([u for u in bits(g[x]) if f[u] == f[y]] == [y]
               for x, y in zip(path, path[1:]))


def shifted(f, paths):
    new = list(f)
    for path in paths:
        new[path[-1]] = -1
        for x, y in zip(path, path[1:]):
            new[x] = f[y]
    return tuple(new)


def apply_layer(g, f, paths, caps):
    check(all(legal_path(g, f, path) for path in paths), "original arrows")
    out = shifted(f, paths)
    check(valid(g, out, caps, False), "parallel legality")
    return out


def dependency_replay():
    # Two arms and a third, irrelevant path. The gain needs both earlier
    # layers, and its neighbourhood also remembers an earlier write.
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6),
             (7, 8), (8, 9), (10, 11), (11, 12), (2, 12)]
    g = graph(13, edges)
    f = (-1, 0, 1, 2, 3, 4, -1, -1, 5, 6, -1, 7, 8)
    layers = [[(0, 1), (6, 5), (7, 8), (10, 11)],
              [(1, 2), (5, 4), (8, 9), (11, 12)]]
    gain = [(2, 3), (4, 3)]
    caps = (2,)*9
    original = f
    for layer in layers:
        original = apply_layer(g, original, layer, caps)
    original = apply_layer(g, original, gain, caps)
    keep = [gain]
    needed = set()
    for layer in reversed(layers):
        for p in keep[-1]:
            for x in p:
                needed.add(x)
                needed.update(bits(g[x]))
        keep.append([p for p in layer if needed.intersection(p)])
    replay = f
    for layer in reversed(keep):
        replay = apply_layer(g, replay, layer, caps)
    check([len(row) for row in keep] == [2, 3, 3] and replay != original
          and replay.count(-1) == f.count(-1)-1, "discarded irrelevant shifts")
    check(all(replay.count(i) == original.count(i) == f.count(i)+(i == 2)
              for i in range(9)), "replay populations")
    reject("omit necessary shift", legal_path(g, f, (1, 2)))
    reject("fork always preserves caps", valid(g, replay, (1,)*9, False))
    for left, right in product(range(1, 5), repeat=2):
        for t in range(1, 5):
            for meet in range(1, t+1):
                a = tuple(range(left+t+1))
                b = tuple(range(len(a), len(a)+right+meet))+a[left+meet:]
                cols = (-1,)+tuple(range(left+t))+(-1,)+tuple(range(20, 20+right))
                cols += tuple(range(left, left+meet-1))
                g = graph(len(cols), list(zip(a, a[1:]))+list(zip(b, b[1:])))
                paths = [a[:left+meet+1], b[:right+meet+1]]
                out = apply_layer(g, cols, paths, (len(g),)*25)
                check(out.count(-1) == 1 and all(out.count(c) == cols.count(c)
                      + (c == cols[paths[0][-1]]) for c in range(25)), "meeting increments")


def movement():
    for n in range(2, 5):
        for g in graphs(n):
            for k in range(2, min(3, n)+1):
                cap = quotas(n, k)
                possible = exact(g, cap)
                for f in product(range(-1, k), repeat=n):
                    if f.count(-1) == 1 and valid(g, f, cap, False):
                        seen = reach(g, f, cap)
                        dist = min((d for t, d in seen.items() if -1 not in t), default=-1)
                        check(dist < 0 or possible, "reach soundness")
                        counts["nontrivial fills"] += int(dist >= 2)
                    if -1 not in f and valid(g, f, (n,)*k, False):
                        ans = transfer(g, f, cap)
                        check(ans is None or (possible and valid(g, ans, cap)),
                              "transfer properness")
    g = template((4, 4, 1), CUT)
    start = (0, 0, 0, -1, 1, 1, 1, 2, 2)
    seen = reach(g, start, (3, 3, 3))
    check(len(seen) > 1 and not any(-1 not in f for f in seen), "closed component")
    g = template((6, 6), CUT)
    f = (0,)*3+(1,)*3+(2,)*2+(3,)*2+(4,)*2
    target = (2, 3, 3, 2, 2)
    check(transfer(g, f, target) is None and exact(g, target), "transfer stall")
    g = graph(6, [(0, 5), (1, 5), (2, 5)])
    check(valid(g, transfer(g, [0, 0, 0, 1, 1, 2], (2, 2, 2)), (2, 2, 2)),
          "intermediate class")
    check(min(counts[t] for t in ("nontrivial fills", "jump", "unique", "long transfer",
                                  "flow reversals")) > 0, "move coverage")
    dependency_replay()


def list_balance(g, names, k):
    f = []
    universe = sorted(set().union(*names))
    for v, row in enumerate(names):
        taken = {f[w] for w in bits(g[v]) if w < v}
        f.append(min(set(row)-taken))
    Q = ceildiv(len(g), k)
    bound = len(g)-(Q-1)*k
    for b, goal in ((Q, 0), (Q-1, bound)):
        while sum(max(f.count(c)-b, 0) for c in universe) > goal:
            queue = [c for c in universe if f.count(c) > b]
            pred = {c: None for c in queue}
            for c in queue:
                if f.count(c) < b:
                    while pred[c] is not None:
                        old, v = pred[c]
                        f[v] = c
                        c = old
                    counts["list corrections"] += 1
                    break
                for v, label in enumerate(f):
                    if label == c:
                        forbidden = {f[y] for y in bits(g[v])}
                        for t in names[v]:
                            if t not in forbidden and t not in pred:
                                pred[t] = (c, v)
                                queue.append(t)
            else:
                raise RuntimeError("list proof stalled")
    check(all(c in names[v] and all(c != f[y] for y in bits(g[v])) for v, c in enumerate(f))
          and max(f.count(c) for c in universe) <= Q
          and sum(f.count(c) == Q for c in universe) <= bound, "strong list")


def lists_and_pairs():
    for n in range(3, 8):
        k = 2
        opt = list(combinations(range(3), k))
        for names in product(opt, repeat=n):
            list_balance(graph(n, [(i, i+1) for i in range(0, n-1, 2)]), names, k)
    for n in range(5, 16):
        g = graph(n, [(v, (v+1) % n) for v in range(n)])
        for a in range(8):
            names = [tuple(j for j in range(5) if j != (i*i+a*i) % 5) for i in range(n)]
            list_balance(g, names, 4)
    # A direct small instance of the two-choice reservoir, with a deleted
    # collision. Average the indicators over all marks and ordered pairs.
    g = graph(3, [(0, 1), (1, 2)])
    opts = [()]+list(permutations(range(3), 2))
    T = Counter()
    for data in product(opts, repeat=3):
        keep = {x for x, pair in enumerate(data) if pair and
                all(set(pair).isdisjoint(data[y]) for y in bits(g[x])) and
                all(sum(bool(data[z]) for z in bits(g[y])) <= 1 for y in bits(g[x]))}
        for x in keep:
            T[data[x]] += 1
        for x in keep:
            check(all(set(data[x]).isdisjoint(data[y]) for y in bits(g[x]) if y in keep),
                  "compatible pairs")
    check(len(T) == 6 and len(set(T.values())) == 1, "pair permutation symmetry")
    for m in range(2, 6):
        rows = list(permutations(range(m), 2))*2
        init = tuple(i for i, j in rows)
        for x, y in permutations(range(m), 2):
            target = tuple(init.count(i)-(i == x)+(i == y) for i in range(m))
            out = list(init)
            out[rows.index((x, y))] = y
            check(tuple(out.count(i) for i in range(m)) == target and
                  all(c in opts0 for c, opts0 in zip(out, rows)), "pair correction")



def weight_and_history():
    # Pool backward words of different lengths; negative letters are starts.
    # Every child contributes exactly one edge even in mixed trees.
    for b, slack, depth in product(range(2, 6), range(2, 8), range(1, 5)):
        W = []
        def grow(prefix, den):
            for j in range(b):
                level = len(prefix)
                term = j == 0 or level+1 == depth
                symbol = -1-j-level*b if term else j+level*b
                new = prefix+(symbol,)
                factor = b+slack+(j % 2)
                if term:
                    W.append((new, den*factor))
                else:
                    grow(new, den*factor)
        grow((), 1)
        mass = sum(F(1, d) for z, d in W)
        check(mass <= 1 and len(set(z for z, d in W)) == len(W), "mixed tree")
        for letter in set(x for z, d in W for x in z):
            check(sum(F(1, d) for z, d in W if letter in z)*slack <= 1,
                  "symbol weight")
        chosen = set(range(1, 1+slack//2))
        check(sum(F(3**len(chosen.intersection(z)), d) for z, d in W) <= 1,
              "exponential majorant")
    scopes = [{0}, {0, 1}, {1, 2}, {2}]
    for word in product(range(4), repeat=6):
        # Follow an actual history, union of earlier histories and depth rule.
        past, rows = [], []
        for i, label in enumerate(word):
            S = scopes[label]
            earlier = [j for j in range(i) if S & scopes[word[j]]]
            rows.append({x: sum(x in scopes[t] for t in word[:i]) for x in S})
            past.append({i}.union(*(past[j] for j in earlier)))
        threshold = 2
        it = next((i for i, P in enumerate(past) if len(P) > threshold), None)
        if it is None:
            continue
        picked = set()
        for j in reversed(range(it)):
            if scopes[word[j]] & scopes[word[it]]:
                picked.update(past[j])
                if len(picked) >= threshold:
                    break
        check(threshold <= len(picked) < 2*threshold, "history interval")
        depths = {it: 0}
        for j in sorted(picked, reverse=True):
            depths[j] = 1+max(d for h, d in depths.items() if scopes[word[h]] & scopes[word[j]])
        cells = []
        for j in picked:
            for x in scopes[word[j]]:
                r = sum(depths[h] > depths[j] and x in scopes[word[h]] for h in picked)
                check(r == rows[j][x], "table indices")
                cells.append((x, r))
        check(len(set(cells)) == len(cells), "disjoint cells")
    # Exact exponential-potential incidence bound for single shifts.
    for g in graphs(4):
        for f in product((-1, 0, 1), repeat=4):
            if not valid(g, f, (4, 4), False):
                continue
            def terms(state):
                return [1 << sum(state[y] == -1 for y in bits(row)) for row in g]
            before = terms(f)
            for (kind, x, c, y), new in moves(g, f, (4, 4)):
                if kind != "unique":
                    continue
                twice = 2*sum(before[z] for z in bits(g[y]))-sum(before[z] for z in bits(g[x]))
                check(2*(sum(terms(new))-sum(before)) <= twice, "shift potential")


def closed_rows():
    for m, q in product(range(2, 7), range(3, 9)):
        r = m*q+1
        cap = tuple(q+int(c == m) for c in range(2*m))
        edges = [(x, r+j*q+((x % q)+z) % q)
                 for x in range(r) for j in range(m) for z in range(2)]
        g = graph(2*m*q+1, edges)
        init = tuple(x//q for x in range(r-1))+(-1,)
        init += tuple(m+x//q for x in range(r-1))
        out = tuple(m if c in {-1, 0} else 0 if c == m else c for c in init)
        comp = {0}
        todo = [0]
        for x in todo:
            for y in bits(g[x]):
                if y not in comp:
                    todo.append(y)
                    comp.add(y)
        check(valid(g, init, cap, False) and valid(g, out, cap)
              and max(map(size, g)) == 2*m+1 and len(comp) == len(g)
              and all(sum(init[y] == c for y in bits(g[x])) == 2
                      for x in range(r) for c in range(m, 2*m)), "connected trap")
        if m == 2 and q in {3, 4}:
            seen = reach(g, init, cap)
            all_left = r*len(list(combinations(range(2*q), q)))
            check(len(seen) == all_left and all(-1 in f[:r] and f[r:] == init[r:]
                                               for f in seen), "closed but feasible")
            reject("every feasible cap search succeeds at q="+str(q), out in seen)
    for e in range(150, 251, 5):
        k = 1 << e
        ell, s = params(k+2)
        check(k >= k//2+2+(s << 18), "trap in main range")


def component_trial(k, t, B, seed, exact_threshold=False):
    p0, H0 = ceildiv(k, t), ceildiv(B, t)
    groups = [(j, h) for j in range(p0) for h in range(2)]
    minimum = 128*k*(p0-1)*H0
    # Disjoint complete multipartite graphs, including unbalanced bipartites
    # and the lower boundary k = 2t + 1 (single-class components).
    order, parts_by_component = 0, []
    target_order = minimum if exact_threshold else minimum + 3*seed + 1
    while order < target_order:
        u = len(parts_by_component)
        if exact_threshold and B == 1:
            sz = 1
        else:
            sz = B - (3*u+seed) % (B//2+1)
            if exact_threshold and order + sz > target_order:
                sz = target_order - order
        if k - 2*t <= 1 or sz == 1:
            parts_by_component.append((sz,))
        else:
            small = 1+(u+seed) % min(k-2*t-1, sz-1)
            parts_by_component.append((sz-small,)+(1,)*small)
        order += sz
    if exact_threshold:
        check(order == minimum, "exact component threshold")
    mu = F(order, 2*k*(p0-1))
    # Vertices can be identified by (component, original part, position).
    stores = {}
    dev = [F(0)]*k
    target, total, at = F(0), 0, 0
    for j, h in groups:
        avail = [i for i in range(k) if i//t != j]
        target += len(avail)*mu
        start = total
        bins = [[] for i in avail]
        while at < len(parts_by_component) and total+sum(parts_by_component[at]) <= target:
            pieces = []
            for y, m in enumerate(parts_by_component[at]):
                for pos in range(0, m, H0):
                    pieces.append([(at, y, z) for z in range(pos, min(m, pos+H0))])
            check(len(pieces) <= k-t and max(map(len, pieces)) <= H0, "component pieces")
            bins.sort(key=len)
            for box, row in zip(bins, sorted(pieces, key=len, reverse=True)):
                box.extend(row)
            total += sum(parts_by_component[at])
            at += 1
        check(abs(total-start-len(avail)*mu) < B and
              max(map(len, bins))-min(map(len, bins)) <= H0, "group mass")
        avail.sort(key=lambda i: dev[i])
        for i, row in zip(avail, sorted(bins, key=len, reverse=True)):
            check(abs(len(row)-mu) <= 2*H0, "block availability")
            stores[j, h, i] = row
            dev[i] += len(row)-mu
    check(total == order and sum(dev) == 0 and max(dev)-min(dev) <= 9*H0,
          "group rounding")
    cap = quotas(order, k)
    cap = cap[seed % k:]+cap[:seed % k]
    d = [dev[i]+F(order, k)-cap[i] for i in range(k)]
    check(all(x.denominator == 1 and abs(x) <= 10*H0 for x in d), "discrepancy")
    d = [int(x) for x in d]
    left, cycle, prefixes = list(range(k)), [], [0]
    while left:
        i = next(i for i in left if d[i]*prefixes[-1] <= 0)
        left.remove(i)
        cycle.append(i)
        prefixes.append(prefixes[-1]+d[i])
    low = prefixes.index(min(prefixes))
    cycle = cycle[low:]+cycle[:low]
    arcs, sum_now = [], 0
    for u, i in enumerate(cycle):
        j = cycle[(u+1) % k]
        sum_now += d[i]
        check(0 <= sum_now <= 20*H0, "cycle prefix")
        if sum_now == 0:
            continue
        if i//t == j//t:
            mid = (i+t) % k
            arcs.extend([(i, mid, 1, sum_now), (mid, j, 0, sum_now)])
            counts["cycle detour"] += 1
        else:
            arcs.append((i, j, 0, sum_now))
    incoming = {}
    for i, j, h, amount in arcs:
        stock = stores[j//t, h, i]
        check(i//t != j//t and len(stock) >= amount and (j, h) not in incoming,
              "cycle inventory")
        incoming[j, h] = stock[-amount:]
        del stock[-amount:]
    for (j, h), row in incoming.items():
        stores[j//t, h, j] = row
    assigned, totals, part = set(), [0]*k, {}
    for (_, _, label), row in stores.items():
        totals[label] += len(row)
        for vertex in row:
            u, y, z = vertex
            if vertex in assigned or part.setdefault((u, label), y) != y:
                raise RuntimeError("component conflict")
            assigned.add(vertex)
    check(len(assigned) == order and tuple(totals) == cap, "component final")


def component_tests():
    for k, t, B in ((5, 1, 5), (6, 2, 9), (7, 2, 11), (8, 3, 17), (12, 4, 13),
                    (13, 5, 8), (16, 6, 21)):
        for seed in range(3):
            component_trial(k, t, B, seed)
    component_trial(5, 2, 1, 0, exact_threshold=True)
    component_trial(5, 2, 3, 0, exact_threshold=True)
    component_trial(5, 2, 3, 1)
    check(counts["cycle detour"] > 0, "detour coverage")
    for ell in range(100, 251, 3):
        D = 1 << ell
        lo, hi = 0, D
        while hi-lo > 1:
            b = (lo+hi)//2
            if b*b >= D*ell**3:
                hi = b
            else:
                lo = b
        t = hi << 20
        check(lo**2 < D*ell**3 <= hi**2 and t*(1 << 16) < D, "square grid")
        T = ceildiv(2*D*ell, t)
        M, th = F(1, 4096*ell), F(4096*ell, t)
        check(T <= t and M*ell+F(4*ell*T, t) < F(1, 32)
              and F(1, 12)-F(4*T*ell, t) >= 32*ell*M and
              2*th <= F(t, 1024*D) and 16*T*ell**2*(1 << 30) <= t
              and t*t >= (1 << 36)*D*ell**3, "square dispersion")
        for k in (D//2, D, 4*D-1):
            for B in (1, t, D, D**3):
                check(128*k*(ceildiv(k, t)-1)*ceildiv(B, t)*t*t <=
                      2048*D*D*(B+t), "component order")
    reject("intermediate inside omitted block", (8+3) % 10 // 3 == 8//3)
    reject("two donors always compatible",
           valid(graph(2, [(0, 1)]), (2, 2), (0, 0, 2)))


def negatives():
    reject("odd palette always fails", not cut_ok(6, 6, 0, 5))
    reject("equal quotas ignore parity", cut_ok(9, 9, 0, 3))
    reject("one isolate repairs every cut", cut_ok(4, 4, 1, 3))
    reject("star centre placed with a leaf", grouped((1, 5), CUT, 3))
    reject("one isolate fills a triple at centre", grouped((1, 10, 1), CUT, 4))
    reject("star fails past pair threshold", not grouped((1, 5), CUT, 4))
    reject("clique five cycle below midpoint", grouped((2,)*5, CYCLE, 4, tuple(range(5))))
    reject("independent five cycle triples always suffice", grouped((3,)*5, CYCLE, 3))
    reject("independent five cycle needs four at t=2", not grouped((2,)*5, CYCLE, 3))
    reject("multipartite divisible total suffices",
           grouped((1, 2, 3), set(combinations(range(3), 2)), 3))
    reject("one clique takes repeat labels", cut_cliques(1, 1, (3,), 2))
    reject("drop edge of W without effect", not exact(removed_cut(5, [1], graph(2, [])),
                                                       (4, 4, 4)))
    reject("repeated difference", sidon(31, [1, 2, 3]))
    reject("wraparound", sidon(6, [1, 2, 4]))
    reject("matched pairs across complete cut", not complement_fails(template((3, 3), CUT), 3))
    reject("no slack in odd component test", complement_fails(template((3, 3), CUT), 4))
    reject("quota subset fictitious residue", 4 in sums(9, 3))
    reject("slot bottleneck", flow([(1, 0), (1, 0)], (1, 1), (1, 1)) is not None)
    reject("cap without properness", valid(graph(2, [(0, 1)]), (0, 0), (2,)))
    reject("properness without cap", valid(graph(2, []), (0, 0), (1, 1)))
    reject("invalid label", valid(graph(2, []), (0, 2), (1, 1)))
    reject("uncovered vertex", valid(graph(2, []), (0, -1), (1, 1)))
    reject("duplicate owner", legal_path(graph(3, [(0, 1), (0, 2)]),
                                         (-1, 0, 0), (0, 1)))
    reject("repeated arrow colour", legal_path(graph(4, [(0, 1), (1, 2), (2, 3)]),
                                               (-1, 0, 1, 0), (0, 1, 2, 3)))
    reject("jump to deficient colour", any(t[0] == "jump" for t, f in
                                           moves(graph(2, []), (-1, 0), (2,))))
    g = graph(4, [(0, 1), (0, 2), (1, 3)])
    reject("disjoint paths cannot conflict",
           valid(g, shifted((-1, -1, 0, 0), [(0, 2), (1, 3)]), (2,), False))
    g = graph(5, [(0, 2), (1, 3), (2, 3), (2, 4), (3, 4)])
    forbidden = {(0, 2): 1, (1, 3): 1, (2, 3): 2, (2, 4): 2, (3, 4): 2}
    def dp(f):
        return all(not (f[x] == c == f[y]) for (x, y), c in forbidden.items())
    f = (-1, -1, 1, 1, 2)
    paths = [(0, 2, 4), (1, 3, 4)]
    check(dp(f) and all(dp(shifted(f, [row])) for row in paths), "individual DP shifts")
    reject("correspondence fork", dp(shifted(f, paths)))
    reject("correspondence forbidden endpoint write", dp(shifted((-1, -1, 1, 2, 2), [(0, 2, 4)])))
    reject("undercount active ceiling", ceilroot3(65) == 4)
    D = 1 << 150
    ell, s = params(D)
    reject("insufficient cubic budget", (s >> 20)**3 >= 384*D**2)
    reject("bad opening charge", 4*4096*D*16 <= (ell*ell)**2)
    scopes = [{0}, {0, 1}, {1, 2}, {2}]
    word = (0, 1, 0, 1, 2, 0)
    past = []
    for i, label in enumerate(word):
        S = scopes[label]
        earlier = [j for j in range(i) if S & scopes[word[j]]]
        past.append({i}.union(*(past[j] for j in earlier)))
    it = next(i for i, P in enumerate(past) if len(P) > 2)
    picked = set()
    for j in reversed(range(it)):
        if scopes[word[j]] & scopes[word[it]]:
            picked.update(past[j])
            if len(picked) >= 2:
                break
    depths = {it: 0}
    for j in sorted(picked, reverse=True):
        depths[j] = 1+max(d for h, d in depths.items() if scopes[word[h]] & scopes[word[j]])
    valid_cells = [
        (x, sum(depths[h] > depths[j] and x in scopes[word[h]] for h in picked))
        for j in picked for x in scopes[word[j]]
    ]
    check(len(set(valid_cells)) == len(valid_cells), "disjoint cells")
    corrupted_cells = [
        (x, r-1 if r > 0 else 0) for x, r in valid_cells
    ]
    reject("reuse table cell on path", len(set(corrupted_cells)) == len(corrupted_cells))
    reject("full at wrong level", 2 == 9-(ceildiv(9, 3)-1)*3)
    check(len(controls) == 39, "negative coverage")


def main():
    audit()
    parameters()
    census()
    fixtures()
    movement()
    closed_rows()
    lists_and_pairs()
    weight_and_history()
    component_tests()
    negatives()
    for label in sorted(counts):
        print(label, counts[label])
    print("semantic controls rejected", len(controls))
    print("Finite tests only. The uniform arguments are analytic.")
    print("PASS")


if __name__ == "__main__":
    main()

