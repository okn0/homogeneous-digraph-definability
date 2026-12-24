import FrameAge
import CounterPrograms

/-!
The diagonal schedule is executable, with no oracle. The infinite model
uses classical choice. Semideciders below range over concrete arbitrary
finite register programs on a single input i indexing the target of
arity i+5. We diagonalise against halting for negative instances.
-/
namespace Logic.Frame
open Logic.Counter

def diagonal : Bits := fun n m =>
  if n = 4 then decide (m = 1)
  else decide (5 ≤ n ∧ 0 < m) && finished (program (n-5)) (n-5) (m-1)

def delta := model (holdsB diagonal)

theorem diagonal_age (e : Bits) (l : Nat) :
    valid diagonal e l = true ↔ ∃ f, Embeds (holdsB e) delta (Init l) f :=
  age_correct _ e l

theorem diagonal_homogeneous : Homogeneous delta :=
  model_homogeneous _

theorem at_time (i t : Nat) :
    holdsB diagonal (i+5) (t+1) ↔ finished (program i) i t = true := by
  simp [holdsB,diagonal,show i+5 ≠ 4 by omega]

theorem scheduled (i : Nat) :
    (∃ r, holdsB diagonal (i+5) r) ↔ Stops (program i) i := by
  constructor
  · rintro ⟨r,h⟩
    cases r with
    | zero => simp [holdsB,diagonal,show i+5 ≠ 4 by omega] at h
    | succ t => exact ⟨t,(at_time i t).mp h⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1,(at_time i t).mpr h⟩

abbrev Fragment := ∀ {n m}, Matrix n m → Prop

def EP {n m : Nat} : Matrix n m → Prop
  | .neg _ => False
  | .conj p q | .disj p q => EP p ∧ EP q
  | .block _ parts => ∀ i, EP (parts i)
  | _ => True

theorem PP.ep {n m : Nat} {p : Matrix n m} (h : PP p) : EP p := by
  induction p <;> simp only [PP,EP] at * <;> grind

def Solvable (frag : Fragment) (i : Nat) : Prop :=
  ∃ r, ∃ p : Matrix (i+5) r, frag p ∧ Defines delta p

def ExtendsPP (frag : Fragment) : Prop :=
  ∀ {n m} (p : Matrix n m), PP p → frag p

theorem solvable_iff {frag : Fragment} (inc : ExtendsPP frag) (i : Nat) :
    Solvable frag i ↔ Stops (program i) i := by
  rw [← scheduled]
  have h := definable_iff_scheduled (holdsB diagonal) (n := i+5) (by omega)
  constructor
  · rintro ⟨r,p,_,d⟩
    exact h.1.mp ⟨r,p,d⟩
  · intro t
    obtain ⟨r,p,g,d⟩ := h.2.mpr t
    exact ⟨r,p,inc p g,d⟩

def NoNegativeMachine (frag : Fragment) : Prop :=
  ¬ ∃ p : Program, ∀ i, Stops p i ↔ ¬Solvable frag i

theorem no_negative {frag : Fragment} (inc : ExtendsPP frag) : NoNegativeMachine frag := by
  rintro ⟨p,h⟩
  have u := h (encode p)
  rw [solvable_iff inc,program_encode] at u
  exact (fun a => u.mp a a) (u.mpr fun a => u.mp a a)

theorem diagonal_fragments :
    NoNegativeMachine PP ∧ NoNegativeMachine EP ∧ NoNegativeMachine (fun _ => True) :=
  ⟨no_negative (fun _ h => h),no_negative (fun _ h => h.ep),
    no_negative (fun _ _ => trivial)⟩

end Logic.Frame
