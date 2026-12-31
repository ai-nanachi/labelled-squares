"""Failure tests for both shortest-word searches and the solver data."""
from pathlib import Path
from based import FORK, bound, positive
from shortest import STEER
from solve import line_test, printed
from radius import walk, distance
from geometry import check,rev

def reject(label,fn,which,*args):
    try:
        fn(*args)
    except ValueError as e:
        if which not in str(e):raise
        print('REJECT',label)
        return
    raise ValueError(('false claim accepted',label))

def main():
    # If the length were two higher, both searches would be obliged
    # to miss an obstruction at the certified radius. They must fail.
    for h in [(4,5,6),(0,3,5),(0,1,4),(0,3,12)]:
        r=distance(h)
        reject(('integer',h),bound,'negative reference loop',h,r)
        reject(('parity',h),walk,'shorter loop',h,r)
    reject('unclosed',line_test,'end positions',(0,3,5),FORK[:-1])
    reject('wrong start',line_test,'illegal move',(0,1,3),FORK)
    reject('zero sign',positive,'negative sign',(4,5,6),STEER+rev(STEER))
    tex=(Path(__file__).resolve().parents[1]/'supplement'/'fixed.tex').read_text('utf8')
    counts=([8,10,12,14,16,18],[40,144,216,116,40,4],[6,19,29,16,6,1])
    reject('permuted profile',printed,'displayed row',tex.replace('144 & 216','216 & 144'),counts)
    reject('wrong arrow',printed,'printed fork',
           tex.replace(r'6\to2,\quad 2\to3',r'6\to2,\quad 3\to2'),counts)
    check(len(FORK)==12,'fork length')
    print('PASS 13 negative tests for fixed-board certificates')
if __name__=='__main__':main()
