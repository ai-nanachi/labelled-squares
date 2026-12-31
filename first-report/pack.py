"""Reproduce the compact build from the small source files.
The initialization-only witnesses remain separate from Mathlib.
Only section wrappers, the import list and comments are generated.
"""
import re
from pathlib import Path

INIT='Witness SpinCore Slides Volume Transport Cyclic Faces Crossings AbelianPath Functional Obstruction StarWord'.split()
GEO='SquareGrid AngleLift DirectAngle TrackCell RealMotion Chamber PlaneCheck ThirteenPath CircleMap SingularEdge'.split()
VALUATION='Signal BoxCost Corners LocalEdge LocalFlat Dyadic Perimeter SimplexTest SingularValue OneStep Detected Thirteen'.split()

FINITE=["StripCore","GroupLogic","SignedChain","Splice","PairGluing","StripConsequences","StripIndex","GroupResult","VectorTest","RankBoard","GridCensus","Moves","Detector","Independent","PhysicalWalks","BoardGeometry","CellsRaw","LoopsAndCycles"]
BRIDGE=["ChainValue","Diamond","Hull","Fan","GaugeValue","GridCost","GridEvaluation","CommonCell","ToChains","PathSum","ClassMap","Potential","Comparison","Classification"]
PLANE=["Characters","PlaneAngles","ProjectLoop","Recover","Sectors","PlaneFan","OrderChambers","Meridian","SingleCrossing","Flip","Sweep","ResolveTies","LocalPrimitive","MeridianSpan","MeridianBound","WindingBasis","CentreTheorem"]
ACTION=["Relabelling","InvariantBit","LabelAction"]
COEFF=["Scalars","Access","NormalCycle","UniversalH1","ChangeOfRing","BinaryFactor","ReadScalars","EveryCoefficient","Fields","AllCentres","ScalarAction","Dimensions"]
EIGHT="GridHexagon MissingCorner SixSteps StarClass LeastSlides UnitColumns".split()
# The template calculation uses Init, and can be checked independently.
DATA=["Schedules","Bends","TestOrbit","Availability","TreeCert","FaceCert","OrbitCert","Atlas","DoubleFork","Plans"]
SHAPES=["EventCodes","Canonical","Credits","Forbidden","Shortening","Selection","Embedding","KernelWord","RealOrbit","OptimalShapes","EveryStart","InitialCounts","StraightFill","NoCrossing","TransferBound","VacancyWalk","BoardPlan","BoardProfile"]
CORE=INIT+GEO+VALUATION+FINITE+BRIDGE+PLANE+ACTION+COEFF+EIGHT
LOCAL=["Isometry","Ascent","TreeMoves","MaskCover","NormalMask","TileFields","Tickets","Blocks","Samples","Summit0","Summit1","Summit2","Summit3","Summit4","Summit5","Summit6","Summit7","Summit8"]
EXACT=["BoardAction","SpatialWords","NineRoots","LabelFields","BestPath","CleanPaths","Bisect","SharedEnd","TestSign","Trim","TicketSound","FenceSound","FiveBounds","AllNine","DistanceTheorem","ClosedForm"]
PROGRAM=["ToCross","SolverTable","RealSolver","OneSite"]
NAMES=CORE+DATA+SHAPES+LOCAL+EXACT+PROGRAM

DEFENDER=re.compile(r'\b(sorry|sorryAx|admit|axiom|opaque|unsafe|implemented_by|extern|run_tac|run_elab|native_decide|ofReduceBool|partial)\b')

def pack(root):
    made={}
    order=[]
    for file,parts,pre in [('SquareMoves',INIT,[]),('SquaredThirteen',GEO+VALUATION,['SquareMoves'])]:
        if len(set(parts))!=len(parts):raise ValueError('repeated module')
        imports=list(pre)
        body=[]
        for name in parts:
            s=(root/(name+'.lean')).read_text(encoding='utf8')
            if DEFENDER.search(s):raise ValueError('unexpected token in '+name)
            order.append(name)
            for k in re.findall(r'^import (\S+)$',s,re.M):
                if k=='Init' or k.startswith('Mathlib.'):
                    if k not in imports:imports.append(k)
                elif k not in order[:-1]:raise ValueError('unexpected dependency '+k)
            s=re.sub(r'^import (\S+)\n','',s,flags=re.M).strip()
            finish='\nend\n' if name!='SquareGrid' and '\nnoncomputable section\n' in '\n'+s else '\n'
            body+=['\n/- ' + name + '.lean -/\nsection File' + name + '\n',s,finish,'end File'+name+'\n']
        made[file+'.lean']=(''.join('import '+k+'\n' for k in imports)+''.join(body)).encode('utf8')
    signed=["SignedChain","Splice","PairGluing","StripConsequences","StripIndex"]
    for name in FINITE:
        if name in signed:
            if name==signed[0]:
                made["StripIndex.lean"]=join(root,["GroupLogic"],signed,order)
            continue
        order.append(name)
        s=(root/(name+'.lean')).read_text(encoding='utf8')
        if DEFENDER.search(s):raise ValueError('unexpected token in '+name)
        if name=='Moves':
            assert s.count('import Crossings\nimport Obstruction\n')==1
            s=s.replace('import Crossings\nimport Obstruction\n','import SquareMoves\n')
        made[name+'.lean']=s.encode('utf8')
    for dest,headers,parts in [("IntegralClassification",["SquaredThirteen","LoopsAndCycles"],BRIDGE),
                               ("CentreMap",["IntegralClassification"],PLANE),
                               ("FullCentres",["CentreMap"],ACTION+COEFF),
                               ("SharpLength",["FullCentres"],EIGHT),
                               ("SchedulesData",["SquareMoves"],DATA),
                               ("AllShapes",["SharpLength","SchedulesData"],SHAPES),
                               ("LowerData",["SchedulesData"],LOCAL),
                               ("Distances",["AllShapes","LowerData"],EXACT),
                               ("ShortestPrograms",["Distances"],PROGRAM)]:
        made[dest+'.lean']=join(root,headers,parts,order)
    if order!=NAMES:raise ValueError('source order')
    return made

def join(root,headers,parts,order):
    lines=[]
    for name in parts:
        s=(root/(name+'.lean')).read_text(encoding='utf8')
        if DEFENDER.search(s):raise ValueError('unexpected token in '+name)
        for dep in re.findall(r'^import (\S+)$',s,re.M):
            if dep.startswith('Mathlib.'):
                if dep not in headers:headers.append(dep)
            elif dep not in order:raise ValueError('order '+dep)
        order.append(name)
        s=re.sub(r'^import (\S+)\n','',s,flags=re.M).strip()
        end='\nend\n' if '\nnoncomputable section\n' in '\n'+s else '\n'
        lines.extend(['\n/- '+name+'.lean -/\nsection File'+name+'\n',s,end,'end File'+name+'\n'])
    return (''.join('import '+k+'\n' for k in headers)+''.join(lines)).encode('utf8')

if __name__=='__main__':
    import sys
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=True)
    for name,data in pack(Path(__file__).resolve().parent/'src').items():
        (out/name).write_bytes(data)
        print(name,len(data))
