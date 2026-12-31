import Bends
import Obstruction
namespace FourByFour.Schedule
open Spin

def silent (s : Board) (w : Script) :=
  s.all fun i => s.all fun j => i==j || turns i j w == 0

def audit (u : Script × Script) : Bool :=
  let w := u.1
  match play start u.2 with
  | none => false
  | some s => w.length==8 && play s w==some s &&
    silent s w && pull (w++w++w) [(0,false)] == [(0,true)]

end FourByFour.Schedule
