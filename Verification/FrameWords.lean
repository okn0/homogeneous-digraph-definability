import FrameBack

/-! Finite checks on the labels 0,...,l-1. No classical decisions are used
by the functions evaluating the forbidden diagrams. -/
namespace Logic.Frame

abbrev Bits := Nat → Nat → Bool
def holdsB (e : Bits) : Graph := fun i j => e i j = true

variable {n m l : Nat} {v w z p : Row} {e : Bits} {E : Graph}

def prepend (x : Nat) (v : Row) : Row
  | 0 => x
  | j+1 => v j

def words (l : Nat) : Nat → List Row
  | 0 => [fun _ => 0]
  | n+1 => (List.range l).flatMap fun x => (words l n).map (prepend x)

theorem word_scope (h : v ∈ words l n) : InScope (Init l) n v := by
  induction n generalizing v with
  | zero =>
    rintro x ⟨i,hi,_⟩
    omega
  | succ n ih =>
    rw [words,List.mem_flatMap] at h
    obtain ⟨x,hx,h⟩ := h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    rintro z ⟨i,hi,rfl⟩
    cases i with
    | zero => exact List.mem_range.mp hx
    | succ i => exact ih hu _ (atIndex u (show i < n by omega))

def MatchOn (n : Nat) (v w : Row) := ∀ i, i < n → w i = v i

theorem word_find (h : InScope (Init l) n v) :
    ∃ w ∈ words l n, MatchOn n v w := by
  induction n generalizing v with
  | zero =>
    exact ⟨(fun _ => 0), by simp [words],fun i hi => by omega⟩
  | succ n ih =>
    have hy : InScope (Init l) n (fun j => v (j+1)) := by
      rintro x ⟨i,hi,rfl⟩
      exact h _ (atIndex v (show i+1 < n+1 by omega))
    obtain ⟨u,hu,eq⟩ := ih hy
    have hx : v 0 < l := h _ (atIndex v (show 0 < n+1 by omega))
    refine ⟨prepend (v 0) u, ?_, ?_⟩
    · rw [words,List.mem_flatMap]
      exact ⟨v 0,List.mem_range.mpr hx,List.mem_map.mpr ⟨u,hu,rfl⟩⟩
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => exact eq i (by omega)

theorem MatchOn.hit (h : MatchOn n v w) (x : Nat) : Hit n w x ↔ Hit n v x := by
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,(h i hi).symm.trans e⟩
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,(h i hi).trans e⟩

theorem MatchOn.shape (h : MatchOn n v w) (s : Shape E n v) : Shape E n w := by
  refine ⟨s.1,?_⟩
  intro i hi j hj ne
  rw [h i hi,h j hj]
  exact s.2 i hi j hj ne

theorem MatchOn.active (h : MatchOn n v w) (a : Active E n v) : Active E n w :=
  a.transport (fun _ x => (h.hit _).mp x) (fun _ x => (h.hit _).mpr x)
    (fun _ _ _ _ => Iff.rfl)

theorem MatchOn.extra (h : MatchOn n v w) (g : MatchOn m z p) (a : Extra E n v m z) :
    Extra E n w m p := by
  constructor
  · intro i hi j hj
    rw [h _ hi,g _ hj]
    exact a.1 _ hi _ hj
  · intro i hi j hj ne
    rw [g _ hi,g _ hj]
    exact a.2 _ hi _ hj ne

def testShape (e : Bits) (n : Nat) (v : Row) : Bool :=
  decide (4 ≤ n) && (List.range n).all fun i => (List.range n).all fun j =>
    decide (i ≠ j →
      (Near n i j → (e (v i) (v j) = true ∧ ¬e (v j) (v i) = true) ∨
        (e (v j) (v i) = true ∧ ¬e (v i) (v j) = true)) ∧
      (¬Near n i j → e (v i) (v j) = true ∧ e (v j) (v i) = true))

def testActive (e : Bits) (n : Nat) (v : Row) : Bool :=
  (List.range n).all fun i => (List.range n).any fun j =>
    decide (e (v i) (v j) = true ∧ ¬e (v j) (v i) = true)

def testExtra (e : Bits) (n : Nat) (v : Row) (m : Nat) (w : Row) : Bool :=
  ((List.range n).all fun i => (List.range m).all fun j =>
    decide (e (v i) (w j) = true ∧ e (w j) (v i) = true)) &&
  ((List.range m).all fun i => (List.range m).all fun j =>
    decide (i ≠ j → e (w i) (w j) = true ∧ e (w j) (w i) = true))

theorem check_shape : testShape e n v = true ↔ Shape (holdsB e) n v := by
  simp only [testShape,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,List.mem_range,
    Shape,Single,One,Both,holdsB]

theorem check_active : testActive e n v = true ↔ Active (holdsB e) n v := by
  simp only [testActive,decide_eq_true_iff,List.all_eq_true,List.any_eq_true,List.mem_range]
  constructor
  · intro h
    rintro x ⟨i,hi,rfl⟩
    obtain ⟨j,hj,a⟩ := h i hi
    exact ⟨_,atIndex v hj,a⟩
  · intro h i hi
    obtain ⟨_,⟨j,hj,rfl⟩,one⟩ := h _ (atIndex v hi)
    exact ⟨j,hj,one⟩

theorem check_extra : testExtra e n v m w = true ↔ Extra (holdsB e) n v m w := by
  simp only [testExtra,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,List.mem_range,
    Extra,Both,holdsB]

end Logic.Frame
