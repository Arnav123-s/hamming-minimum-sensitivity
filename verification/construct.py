# SPDX-License-Identifier: Apache-2.0
"""The Boolean coloring. A word uses four rows followed by m data symbols."""
from itertools import chain
from collections.abc import Sequence


def valid(n, q):
    if type(q) is not int or q < 2 or type(n) is not int or n < 1:
        raise ValueError("require n >= 1 and q >= 2")


def design(n, q):
    """Return None for the small threshold case, otherwise return (k, m)."""
    valid(n,q)
    if n <= 8:
        return None
    k = 1
    while n > 4*(k+1) + q**(4*k):
        k += 1
    return k, n-4*(k+1)


def readout(flags, datum):
    a,b,c,d = flags
    if d:
        return not (b and a) if c else not b
    if c:
        return not a
    return False if (a or b) else datum


def checkword(x,q):
    valid(len(x),q)
    if any(type(a) is not int or a < 0 or a >= q for a in x):
        raise ValueError("invalid symbol")


def lift(x: Sequence[int], q: int, k: int, m: int) -> bool:
    """Use the first position in each row for the balancing symbol."""
    checkword(x,q)
    if (type(k) is not int or k < 0 or type(m) is not int or m < 1
            or len(x) != 4*(k+1)+m or m > q**(4*k)):
        raise ValueError("invalid address array")
    rows = [x[r*(k+1):(r+1)*(k+1)] for r in range(4)]
    flags = tuple(sum(row)%q != 0 for row in rows)
    value = 0
    for digit in chain.from_iterable(row[1:] for row in rows):
        value = value*q + digit
    slot = value if value < m else 0
    return readout(flags, x[4*(k+1)+slot] == 0)


def color(x: Sequence[int], q: int) -> bool:
    """Every input coordinate is essential, for every positive dimension."""
    p = design(len(x),q)
    if p is None:
        checkword(x,q)
        return 2*sum(a==0 for a in x) > len(x)
    return lift(x,q,*p)


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("q",type=int)
    cli.add_argument("word",type=int,nargs="+")
    opt = cli.parse_args()
    print(int(color(opt.word,opt.q)))
