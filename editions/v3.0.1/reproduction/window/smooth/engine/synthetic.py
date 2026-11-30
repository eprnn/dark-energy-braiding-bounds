"""Outcome-free regressions for the Astra extension."""
from dataclasses import replace
from fractions import Fraction as F

import numpy as np
from flint import arb,ctx,fmpq as Q

from arctan import Candidate as PositiveCandidate, Mesh
from background import ParameterBox
from compact import Candidate, Window, mesh_hash, nodes, propose, source, verify
from grade import GRID, bound, paired, translate_original
from tanh_table import exact


def must_fail(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("malformed input did not fail closed")


def hull(*w):
    return tuple((exact(x),exact(x)) for x in (".31",".689",*w))


def geometry():
    old,new=map(Window,(2,4))
    assert nodes(old)[0]==Q(1,3) and nodes(new)[0]==Q(1,5)
    assert nodes(old)[-1]==nodes(new)[-1]==1
    assert Q(1,3) in nodes(new) and Q(10,31) in nodes(new)
    assert len(nodes(old))==194 and len(nodes(new))<=257
    assert mesh_hash(nodes(old))!=mesh_hash(nodes(new))
    oldp,newp=source(old),source(new)
    with ctx.workprec(160):
        for a in (Q(1),Q(2,3),Q(1,3)):
            old_cell,new_cell=(s.geometry(a,a) for s in (oldp,newp))
            for first,second in zip(old_cell.integral_basis,new_cell.integral_basis,strict=True):
                assert first.overlaps(second)
        for z in (Q(2),exact("2.099999"),exact("2.1"),exact("2.100001"),exact("3.999999"),Q(4)):
            a=1/(1+z)
            g=newp.geometry(a,a)
            assert sum(g.sigma_basis,arb(0)).contains(1)
            assert sum(g.integral_basis,arb(0)).overlaps(arb(1+z).log())
        assert Q(2) in newp.table.knots and Q(21,10) in newp.table.knots
        x=newp.bind(ParameterBox.parse("A",hull("-.8","-.85","-.9","-1.4")))
        assert all(oldp.w_log_x(x,oldp.geometry(a,b))[0]>0
                   for a,b in zip(nodes(old)[:-1],nodes(old)[1:],strict=True))
        assert newp.w_log_x(x,newp.geometry(Q(1,5),Q(1,5)))[0]<0
        assert newp.w_log_x(x,newp.geometry(Q(1),Q(1)))[1].contains(0)
        must_fail(lambda:newp.table.integrals("4.000001"))
        must_fail(lambda:newp.geometry(exact("0.199999"),Q(1)))
        must_fail(lambda:oldp.table.integrals("2.000001"))


def proofs():
    box=hull(*(["-1.8"]*4))
    positive=hull("-.8","-.85","-.9","-.95")
    for old_or_new in (2,4):
        window=Window(old_or_new)
        for ratio,amp in ((".06","U"),(".10","C1")):
            trial=propose(window,box,ratio,amp)
            assert trial is not None
            cert=verify(window,box,Candidate.parse(trial.record()))
            assert cert is not None and cert.crossing_margin>0 and cert.min_slope_margin>0
            assert verify(window,box,replace(trial,slopes=(Q(10000),*trial.slopes[1:]))) is None
            must_fail(lambda:verify(Window(6-old_or_new),box,trial))
        mesh=Mesh("A",z_max=old_or_new)
        obj=mesh.bind(ParameterBox.parse("A",positive))
        zero=PositiveCandidate(Q(0),tuple(Q(0) for _ in mesh.knots))
        assert mesh.verify(obj,zero,exact(".06"),0) is not None
        assert mesh.verify(obj,zero,exact(".06"),1) is not None


def grades():
    old=np.zeros((6,3),dtype=np.int8)
    old[1,0]=1
    old[2,1]=-1
    wide=translate_original(old)
    later=np.zeros_like(wide)
    later[0,2]=-1
    verify_old,verify_wide=paired(wide,later,transfer=True)
    assert verify_wide[0,0]==1 and verify_old[0,2]==-1
    assert verify_wide[1,1]==0  # Old compatibility cannot extend.
    assert verify_wide[9,0]==0  # Classes remain separate in this record.
    later[0,0]=-1
    must_fail(lambda:paired(wide,later,transfer=True))
    assert bound((2,3,5,7,11,13))==(F(1,17),F(9,10))
    assert len(GRID)==18


if __name__=="__main__":
    geometry()
    proofs()
    grades()
    print("PASS old/new seam, three transitions, whole-window positivity, strict barriers and C1 witnesses")
    print("PASS fixed denominator, within-class narrowing and refusal of opposite window proofs")
