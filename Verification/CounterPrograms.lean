import Std

/-!
A concrete enumeration of finite counter machines. An instruction either
halts, increments one register and jumps, or branches on a register,
decrementing it on the positive branch. Falling off the program halts.
-/
namespace Logic.Counter

def pair : Nat → Nat → Nat
  | 0, y => 2*y + 1
  | x+1, y => 2*pair x y

theorem pair_gt (x y : Nat) : y < pair x y := by
  induction x with
  | zero => rw [pair]; omega
  | succ x ih => rw [pair]; omega

def unpair (n : Nat) : Nat × Nat :=
  if n = 0 ∨ n%2 ≠ 0 then (0,n/2)
  else ((unpair (n/2)).1 + 1,(unpair (n/2)).2)
termination_by n
decreasing_by all_goals omega

theorem unpair_pair (x y : Nat) : unpair (pair x y) = (x,y) := by
  induction x with
  | zero =>
    rw [pair,unpair,if_pos (by omega),show (2*y+1)/2 = y by omega]
  | succ x ih =>
    have t := pair_gt x y
    rw [pair,unpair,if_neg (by omega),show (2*pair x y)/2 = pair x y by omega,ih]

inductive Instr where
  | stop
  | inc (r next : Nat)
  | branch (r posTarget zeroTarget : Nat)
  deriving Repr

def encodeI : Instr → Nat
  | .stop => 0
  | .inc r j => 2*pair r j
  | .branch r j k => 2*pair r (pair j k) + 1

def decodeI (u : Nat) : Instr :=
  if u = 0 then .stop
  else
    let (r,t) := unpair (u/2)
    if u%2 = 0 then .inc r t
    else .branch r (unpair t).1 (unpair t).2

theorem decode_encodeI (i : Instr) : decodeI (encodeI i) = i := by
  cases i with
  | stop => rfl
  | inc r j =>
    have t := pair_gt r j
    simp only [encodeI,decodeI,if_neg (show 2*pair r j ≠ 0 by omega),
      show 2*pair r j/2 = pair r j by omega,unpair_pair, if_pos (show 2*pair r j%2=0 by omega)]
  | branch r j k =>
    let a := pair r (pair j k)
    change decodeI (2*a+1) = _
    simp only [decodeI,if_neg (show 2*a+1 ≠ 0 by omega),
      show (2*a+1)/2 = a by omega, if_neg (show ¬(2*a+1)%2=0 by omega)]
    simp [a,unpair_pair]

abbrev Program := List Instr

def encode : Program → Nat
  | [] => 0
  | i :: p => pair (encodeI i) (encode p)

def readCode : Nat → Nat → Program
  | 0, _ => []
  | k+1, u =>
    if u = 0 then []
    else decodeI (unpair u).1 :: readCode k (unpair u).2

theorem read_encode {p : Program} {k : Nat} (t : encode p ≤ k) :
    readCode k (encode p) = p := by
  induction p generalizing k with
  | nil => cases k <;> simp [readCode,encode]
  | cons i p ih =>
    have gt := pair_gt (encodeI i) (encode p)
    rw [encode] at t
    cases k with
    | zero => omega
    | succ k =>
      rw [encode,readCode,if_neg (by omega),unpair_pair]
      simp only [decode_encodeI,ih (show encode p ≤ k by omega)]

def program (i : Nat) := readCode i i

theorem program_encode (p : Program) : program (encode p) = p :=
  read_encode (Nat.le_refl _)

abbrev State := Nat × (Nat → Nat)

def writeReg (s : State) (r v j : Nat) : State :=
  (j,fun i => if i = r then v else s.2 i)

def step (p : Program) (s : State) : State :=
  match p[s.1]?.getD .stop with
  | .stop => s
  | .inc r j => writeReg s r (s.2 r + 1) j
  | .branch r j k => if s.2 r = 0 then (k,s.2) else writeReg s r (s.2 r - 1) j

def run (p : Program) (x : Nat) : Nat → State
  | 0 => (0,fun i => if i = 0 then x else 0)
  | t+1 => step p (run p x t)

def finished (p : Program) (x t : Nat) : Bool :=
  match p[(run p x t).1]?.getD .stop with
  | .stop => true
  | _ => false

def Stops (p : Program) (x : Nat) : Prop := ∃ t, finished p x t = true

end Logic.Counter
