"""Independent circuit runs using Stim. Install stim==1.16.0 to use this
optional script. The default exact check uses no simulation package."""
import argparse
from collections import defaultdict
from pathlib import Path
import random
import sys
import stim
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from diagnostics.advantage import crossed_protocol, triangular_protocol


def ensure(ok,why):
    if not ok:
        raise ValueError(why)


def simulate(m,samples):
    graph = triangular_protocol(m,emit=True)
    k = 2*(3*((2*m+1)//3)-m+1)
    terminals = [tuple(m*int(i==corner) for i in range(3)) for corner in range(3)]
    return dict(m=m,**run(graph,k,terminals,samples))


def simulate_cross(b,w,samples):
    k,graph = crossed_protocol(b,w)
    return dict(copies=b,bridge=w,**run(graph,k,list(range(3)),samples))


def run(graph,k,terminals,samples):
    checks = 3*k
    pairs = sum(len(labels) for cap,labels in graph.values())
    qubits = 2*(pairs+checks)
    # Construct physical Pauli operators. No access to face potentials,
    # rank calculations, stabilizer tableaus or the expected output signs.
    local = defaultdict(list)
    signs = [False]*checks
    j = 0
    for (v,w),(cap,labels) in graph.items():
        ensure(len(labels)<=cap,"budget")
        for a,b in labels:
            local[v].append((2*j,a,b))
            local[w].append((2*j+1,a,b))
            # XX and ZZ on Phi+ are positive. YY is negative.
            for row in range(checks):
                signs[row] ^= bool((a&b)>>row&1)
            j += 1
    outputs = {}
    for corner in range(3):
        v = terminals[corner]
        for bit in range(k):
            # X X X, then Z on corners 1 and 2, then Z on 0 and 2.
            z = (int(corner!=0)<<(k+bit)) | (int(corner!=1)<<(2*k+bit))
            local[v].append((2*j,1<<bit,z))
            outputs[corner,bit] = 2*j+1
            j += 1
    ensure(2*j==qubits,"wire count")
    measures = []
    for wires in local.values():
        cluster = []
        for row in range(checks):
            op = stim.PauliString(qubits)
            for wire,x,z in wires:
                op[wire] = "_XZY"[((x>>row)&1)+2*((z>>row)&1)]
            if op.weight:
                ensure(all(op.commutes(other) for other in cluster),"local commutation")
                cluster.append(op)
                measures.append((row,op))
    targets = []
    for row in range(checks):
        op = stim.PauliString(qubits)
        for corner in range(3):
            if row<k:
                op[outputs[corner,row]] = 'X'
            elif (row<2*k and corner!=0) or (row>=2*k and corner!=1):
                op[outputs[corner,row%k]] = 'Z'
        targets.append(op)
    corrections = 0
    for trial in range(samples):
        sim = stim.TableauSimulator(seed=1973+trial)
        for j in range(0,qubits,2):
            sim.h(j)
            sim.cx(j,j+1)
        if trial%3==2:
            # Even the final Z measurements can precede the messages.
            raw = {a:sim.measure(q) for a,q in outputs.items()}
        syndrome = list(signs)
        random.Random(trial).shuffle(measures)
        for row,op in measures:
            syndrome[row] ^= sim.measure_observable(op)
        if trial%3==2:
            for z in range(k):
                ensure(raw[0,z]^syndrome[2*k+z]==raw[2,z]==raw[1,z]^syndrome[k+z],
                       "measurement-first keys disagree")
            continue
        for row,op in enumerate(targets):
            expected = -1 if syndrome[row] else 1
            ensure(sim.peek_observable_expectation(op)==expected,"Pauli sign")
        for row,negative in enumerate(syndrome):
            if negative:
                corrections += 1
                if row<k:
                    sim.z(outputs[2,row])
                elif row<2*k:
                    sim.x(outputs[1,row-k])
                else:
                    sim.x(outputs[0,row-2*k])
        ensure(all(sim.peek_observable_expectation(op)==1 for op in targets),"not GHZ")
    return dict(GHZ=k,sites=len(local),qubits=qubits,checks=checks,
                measured=len(measures),coherent=samples-samples//3,keys=samples//3,
                corrections=corrections)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size",type=int,default=6)
    parser.add_argument("--samples",type=int,default=18)
    parser.add_argument("--cross",type=int,nargs=2,metavar=("COPIES","BRIDGE"),
                        help="simulate the crossed network instead of the lattice")
    args = parser.parse_args()
    ensure(2<=args.size<=24 and 1<=args.samples<=1000,"range")
    if args.cross is not None:
        b,w = args.cross
        ensure(1<=b<=20 and 0<=w<=80,"crossed range")
        result = simulate_cross(b,w,args.samples)
    else:
        result = simulate(args.size,args.samples)
    print("Stim",stim.__version__,result)
