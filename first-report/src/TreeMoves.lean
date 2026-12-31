/- A finite search over ordered, labelled half-words. Bit i in the
   low sixteen places of h indicates a vacancy. A move is coded by
   its source (low four bits) and direction (up, left, right, down). -/
import Schedules
namespace FourByFour.Fence
open Schedule

def src (a : Nat) := a%16
def dst (a : Nat) :=
  let x := a%16
  let d := a/16
  if d=0 then x-4 else if d=1 then x-1 else if d=2 then x+1 else x+4

def step (a : Nat) : Move := (src a,dst a)
def ordinal (m : Move) := 16*m.1+m.2
def index (m : Move) :=
  m.1 + if m.2+4=m.1 then 0 else
    if m.2+1=m.1 then 16 else if m.2=m.1+1 then 32 else 48

def shifts (h : Nat) : Nat :=
  let s := h ^^^ 65535
  ((h <<< 4) &&& s) |||
  (((h <<< 1) &&& 0xEEEE &&& s) <<< 16) |||
  (((h >>> 1) &&& 0x7777 &&& s) <<< 32) |||
  (((h >>> 4) &&& s) <<< 48)

def goHoles (h i : Nat) := (h ^^^ (1 <<< src i)) ^^^ (1 <<< dst i)

def goTiles (b i : Nat) :=
  let l := 4 * src i
  let x := (b >>> l) &&& 15
  (b ^^^ (x <<< l)) ||| (x <<< (4*dst i))

def allMask : Nat := 0xffffffffffffffff
def oldMask : Nat := 0x8000800000008000c000c0008000c000e0006000c000e0007000300060007000b80098003000b800dc00cc009800dc00ee00e600cc00ee00f700f300e6007700fb80f980f300bb80fdc0fcc0f980ddc0fee0fe60fcc0eee0ff70ff30fe60f770ffb8ff98ff30fbb8ffdcffccff98fddcffeeffe6ffccfee0000000000000000000000000000000008000800000008000c000c0008000c000e000e000c0006000f000f000e0003000f800f800f0009800fc00fc00f800cc00fe00fe00fc00e600ff00ff00fe00f300ff80ff80ff00f980ffc0ffc0ff80fcc0ffe0ffe0ffc0fe60fff0fff0ffe0ff30fff8fff8fff0ff98fffcfffcfff8ffc000000000000000008000800000008000c000c0008000c000e000e000c0006000f000f000e0003000f800f800f0009800fc00fc00f800cc00fe00fe00fc00e600ff00ff00fe00f300ff80ff80ff00f980ffc0ffc0ff80fcc0ffe0ffe0ffc0fe60fff0fff0ffe0ff30fff8fff8fff0ff98fffcfffcfff8ffc0fffefffefffcffe000000000000000008000800000008000c000c0008000c000e000e000c000e000f000f000e0007000f800f800f000b800fc00fc00f800dc00fe00fe00fc00ee00ff00ff00fe00f700ff80ff80ff00fb80ffc0ffc0ff80fdc0ffe0ffe0ffc0fee0fff0fff0ffe0ff60fff8fff8fff0ffa0fffcfffcfff8ffc0fffefffefffcffe0
def ownMask : Nat := 0x8800c0008000800044006000c0004000220030006000200011009800300010008880cc009800080044406600cc0004002220330066000200111019803300010008880cc019808080044406600cc0404002220330066020200111019803301010008800cc019808080044006600cc04040022003300660202001100190033010f9800c00080008000cc00e0004000c00066007000a0006000330038005000300019801c00280098000cc00e001400cc00066007000a0066000330038005003300019801c00280198000cc00e001400cc00066007000a0066000330038005003300019001c00280198000c000e001400cc00060007000a0066000300030005003dcc00a000c000c00066005000e0006000330028007000300019801400380098000cc00a001c00cc00066005000e0066000330028007003300019801400380198000cc00a001c00cc00066005000e0066000330028007003300019001400380198000c000a001c00cc00060005000e0066000300020007003f000100010002001e8080cc009800880040406600cc0044002020330066002200101019803300110008080cc019808880040406600cc0444002020330066022200101019803301110008000cc019808880040006600cc04440020003300660222001000190033011f0009000d001b009f00050007000f005f000300020007003f000100010002001e

def row (x i : Nat) := (x >>> (64*i)) &&& allMask

def enable (d i : Nat) := (d &&& row oldMask i) ||| row ownMask i

def traverse (test : Nat → Bool) : Nat → Nat → Bool
  | 0,n => n==0
  | k+1,n =>
    if n=0 then true else
    let i := n.log2
    test i && traverse test k (n ^^^ (1 <<< i))

def search (ok : Nat → Nat → Script → Bool) : Nat → Nat → Nat → Nat → Script → Bool
  | 0,b,_,_,w => ok 0 b w
  | k+1,b,h,d,w =>
    ok (k+1) b w && traverse (fun i =>
      search ok k (goTiles b i) (goHoles h i) (enable d i) (step i::w)) 12 (shifts h &&& d)

end FourByFour.Fence
