"""Finite checks for the three division polynomials. Uses Python 3 integers."""
from itertools import product
from math import isqrt, prod


def primes(bound):
    return [l for l in range(3, bound+1, 2)
            if all(l % d for d in range(2, isqrt(l)+1))]


def element(l, p):
    """An element of order p, where p is prime and p divides l-1."""
    for a in range(2, l):
        b = pow(a, (l-1)//p, l)
        if b != 1:
            return b
    raise AssertionError


def character(l, p):
    """Logarithmic character of order p, undefined at zero."""
    # Construct the cosets of p-th powers once, including the kernel.
    powers = {pow(i,p,l) for i in range(1,l)}
    g = next(i for i in range(2,l) if i not in powers)
    logs = [None]*l
    for e in range(p):
        a = pow(g,e,l)
        for x in powers:
            logs[a*x % l] = e
    return logs


def traces(l, p):
    """The p entries z^i+z^(-i) in F_l for some primitive p-th root z."""
    if l % p == 1:
        z = element(l, p)
        a = (z+pow(z, -1, l)) % l
    else:
        assert l % p == p-1
        # roots of T_p(a)=2 other than 2
        for a in range(l):
            if a == 2:
                continue
            u, v = 2, a
            for _ in range(p):
                u, v = v, (a*v-u) % l
            if u == 2:
                break
        else:
            raise AssertionError
    h = [2, a]
    while len(h) < p:
        h.append((a*h[-1]-h[-2]) % l)
    return h


def real_test(l, p, q, h, delta, vectors):
    """Map the possible local vectors of characters to global unit indices."""
    m = (p-1)//2
    log = character(l, q)
    hlog = [log[(2+t) % l] for t in h]
    pi = [(2-t)*pow(2+t, -1, l) % l for t in h[1:m+1]]
    groups = {}
    for vec in vectors:
        key = tuple((delta*(2*log[p]+log[pi[i-1]]) +
                     sum(e*hlog[i*j % p] for j, e in enumerate(vec, 1))) % q
                    for i in range(1, m+1))
        groups.setdefault(key, set()).add(vec)

    # Filter on the first coordinate if u is nonzero.
    valid = {key[0] for key in groups}
    def possible(u, v):
        # Return all matching unit indices at the point (u:v).
        if u:
            x = log[(u+pi[0]*v) % l]
            if x is not None and (x-log[u]) % q not in valid:
                return ()
        values = [log[(u+t*v) % l] for t in pi]
        if not u:
            return set().union(*(vs for key, vs in groups.items()
                                if len({(x-y) % q for x, y in zip(values, key)}) == 1))
        if None in values:
            # The unit and pi factors give a known sum of characters.
            values[values.index(None)] = (delta*p*log[p]+m*log[u]
                                          -sum(x or 0 for x in values)) % q
        return groups.get(tuple((x-log[u]) % q for x in values), ())
    # Candidates (u:v) for this side have (1+pi[0]*v/u)
    # of character in valid or zero, unless u is zero.
    inv = pow(pi[0], -1, l)
    def points():
        yield 0,1
        for x in range(l):
            if x == 0 or log[x] in valid:
                yield 1,(x-1)*inv % l
    return possible, len(groups), points


def local(l, p, r, s, a, b, pairs):
    h = traces(l,p)
    size = (p-3)//2
    if pairs is None:
        left = list(product(range(r), repeat=size))
        right = list(product(range(s), repeat=size))
    else:
        left = {i for i,j in pairs}
        right = {j for i,j in pairs}
    L, nl, lp = real_test(l,p,r,h,a,left)
    R, nr, rp = real_test(l,p,s,h,b,right)
    if pairs is None:
        assert nl == len(left) and nr == len(right)
    allowed = {}
    points = lp() if r > s else ((v,u) for u,v in rp())
    for u,v in points:
        if r > s:
            ll = L(u,v)
            if not ll: continue
            rr = R(v,u)
        else:
            rr = R(v,u)
            if not rr: continue
            ll = L(u,v)
        for j,k in product(ll,rr):
            if pairs is None or (j,k) in pairs:
                allowed.setdefault((j,k),set()).add(0 if not u else 1 if not v else 2)
    return allowed


def real(p, r, s):
    start = [727,463,2113] if p == 7 else [43,463]
    for a,b in [(0,0),(1,0),(0,1)]:
        bound = 26000 if p == 11 else (97000 if b else 36000)
        aux = [l for l in primes(bound) if l % p in (1,p-1) and (l-1) % (r*s) == 0]
        pairs = None
        for l in start:
            pairs = set(local(l,p,r,s,a,b,pairs))
        good = {k:[[],[]] for k in pairs}
        for l in aux:
            hits = local(l,p,r,s,a,b,pairs)
            for k in pairs:
                loc = hits.get(k,set())
                for i in (0,1):
                    if loc == {i}:
                        good[k][i].append(l)
        for k in sorted(pairs):
            i = 0 if 463 in good[k][0] else 1
            ls = good[k][i]
            assert 463 in ls and prod(ls)**(p*(s if i else r)) > 10**4500
            print(p,a,b,k,'uv'[i],len(ls),len(str(prod(ls))),flush=True)


def cubic_test(l, p, q, rows):
    # Normalize as (u:1) and (1:0). Character values are additive.
    log = character(l,q)
    z = element(l,p)
    roots = [(pow(z,i,l), pow(z,-i,l)) for i in range(1,(p+1)//2)]
    out = {row:set() for row in rows}
    for i in range(l+1):
        u,v = (i,1) if i < l else (1,0)
        for t,w in roots:
            x,y = log[(u+t*v)%l],log[(u+w*v)%l]
            if x is not None and y is not None and x != y:
                break
        else:
            A = (pow(u,p,l)+v) % l
            B = (pow(u,p,l)-8*v) % l
            C = sum(u**(p-1-h)*(-v)**h for h in range(p)) % l
            for k,j,e in rows:
                equations = [(p, A, k*log[3]), (p, B, j*log[3]),
                             (p-1, C, e*log[p])]
                for scale in range(q):
                    if all(not x or (d*scale+log[x]-b) % q == 0
                           for d,x,b in equations):
                        out[k,j,e].add(i)
                        break
    return out


def cubic():
    aux = [l for l in primes(30000) if l%77 == 1]
    for p,q in [(7,11),(11,7)]:
        cases = [(1,1), (q-1,2), ((q+1)//2,2), (2,q-1), (2,(q+1)//2)]
        rows = [(k,j,e) for k,j in cases for e in (0,1)]
        init = cubic_test(463,p,q,rows)
        rows = [row for row in rows if init[row]]
        assert rows == [(q-1,2,1), ((q+1)//2,2,1)]
        goods = {row:[] for row in rows}
        for l in aux:
            hits = cubic_test(l,p,q,rows)
            for row in rows:
                if hits[row] == {l-1}:
                    goods[row].append(l)
                else:
                    assert l > 6007
        for row,ls in goods.items():
            assert prod(ls)**231 > 2**39 * 10**36250
            print(3,p,row,len(ls),len(str(prod(ls))),flush=True)


if __name__ == '__main__':
    cubic()
    real(7,11,3)
    real(11,3,7)
