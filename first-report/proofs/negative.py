"""Mutation tests for the current article. Mutations are made only in memory."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from verify9 import read, grid, clasp, order, verify
from geometry import lift, rev, word, check


def corrupt(label, fn, *args):
    try:
        with redirect_stdout(StringIO()):
            fn(*args)
    except (ValueError, KeyError, IndexError, TypeError) as exc:
        print('REJECT',label,'-',str(exc)[:85])
        return
    raise RuntimeError('bad input accepted: '+label)


def main():
    data=read()
    roots,P=grid(data)
    with redirect_stdout(StringIO()):
        verify(data)
    print('Unmodified control accepted')
    d=deepcopy(data)
    d['squares'][1][0] ^= 1
    corrupt('occupancy changed',grid,d)
    d=deepcopy(data)
    d['squares'][1][2]=d['squares'][1][1]
    corrupt('coincident sources',grid,d)
    d=deepcopy(data)
    d['squares'][0]=d['squares'][1]
    corrupt('duplicate square replacing a required one',grid,d)
    d=deepcopy(data)
    d['squaresOfExchanges'][1]=1999
    corrupt('wrong base occupancy',grid,d)
    C=deepcopy(data['commutator'])
    C[0][0] = -C[0][0]
    corrupt('reversed square',clasp,roots,P,C)
    C=deepcopy(data['commutator'])
    C[4][0] = 44
    corrupt('illicit second corner in free identity',clasp,roots,P,C)
    C=deepcopy(data['commutator'])
    C[4][1].pop()
    corrupt('lost transport letter',clasp,roots,P,C)
    C=deepcopy(data['commutator'])
    C.pop()
    corrupt('missing factor',clasp,roots,P,C)
    d=deepcopy(data)
    d['levels'][0]['elim'][0][0]=1
    corrupt('absent pivot',order,d,roots,P)
    d=deepcopy(data)
    d['levels'][0]['proof'][0][0]=46
    corrupt('circular inference',order,d,roots,P)
    d=deepcopy(data)
    v=next(t for t in d['levels'][0]['proof'] if isinstance(t[1],list))
    v[1][0]+=1
    corrupt('prefix applied in wrong position',order,d,roots,P)
    d=deepcopy(data)
    d['levels'][0]['paths'][0]=[]
    corrupt('incorrect representative',order,d,roots,P)
    d=deepcopy(data)
    d['levels'][1]['in'][0][0]=1
    corrupt('old generator used after elimination',order,d,roots,P)
    d=deepcopy(data)
    d['levels'][2]['alive'].pop()
    corrupt('silent loss of a generator',order,d,roots,P)
    d=deepcopy(data)
    d['levels'][-1]['sq']=1
    corrupt('lost order-two bound',order,d,roots,P)
    A=[(1,5),(0,1),(5,4),(4,0)]
    B=[(10,6),(9,10),(6,5),(5,9)]
    H=set(range(16))-{4,5,6}
    corrupt('move into occupied square',word,H,[(1,0)])
    corrupt('jump over a grid site',word,H,[(0,6)])
    w=A+B+rev(B)+rev(A)
    check(word(H,w)=={i:i for i in H},'identity path')
    check(lift(3*w)=={0:2**24},'cancellation must have positive sign')
    print('CONTROL ordinary cancellation has positive sign')
    print('PASS 17 corruptions rejected')


if __name__=='__main__':
    main()
