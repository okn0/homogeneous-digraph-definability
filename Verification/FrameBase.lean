import Std

/-!
Finite directed cycle diagrams for Effective/graph.tex.
Indexing a tuple by a function on ℕ uses only its initial segment.
-/
namespace Logic.Frame

abbrev Graph := Nat → Nat → Prop
abbrev Row := Nat → Nat
abbrev Nodes := Nat → Prop
abbrev Schedule := Nat → Nat → Prop

def Hit (n : Nat) (v : Row) (x : Nat) : Prop := ∃ i, i < n ∧ v i = x

def Free (E : Graph) : Prop := ∀ x, ¬ E x x

def One (E : Graph) (x y : Nat) := E x y ∧ ¬ E y x

def Single (E : Graph) (x y : Nat) := One E x y ∨ One E y x

def Both (E : Graph) (x y : Nat) := E x y ∧ E y x

def Near (n i j : Nat) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i+1 = n ∧ j = 0) ∨ (j+1 = n ∧ i = 0)

def next (n i : Nat) := if i+1 = n then 0 else i+1
def prev (n i : Nat) := if i = 0 then n-1 else i-1

def Shape (E : Graph) (n : Nat) (v : Row) : Prop :=
  4 ≤ n ∧ ∀ i, i < n → ∀ j, j < n → i ≠ j →
    (Near n i j → Single E (v i) (v j)) ∧
    (¬ Near n i j → Both E (v i) (v j))

def Active (E : Graph) (n : Nat) (v : Row) : Prop :=
  ∀ x, Hit n v x → ∃ y, Hit n v y ∧ One E x y

def Extra (E : Graph) (n : Nat) (v : Row) (m : Nat) (w : Row) : Prop :=
  (∀ i, i < n → ∀ j, j < m → Both E (v i) (w j)) ∧
  (∀ i, i < m → ∀ j, j < m → i ≠ j → Both E (w i) (w j))

def InScope (U : Nodes) (n : Nat) (v : Row) := ∀ x, Hit n v x → U x

def Legal (b : Schedule) (E : Graph) (U : Nodes) : Prop :=
  ∀ n m v w, b n m → InScope U n v → InScope U m w →
    Shape E n v → Active E n v → Extra E n v m w → False

def ActsOn (U : Nodes) (f : Row) : Prop :=
  ∀ x, U x → ∀ y, U y → f x = f y → x = y

def Embeds (F E : Graph) (U : Nodes) (f : Row) : Prop :=
  ActsOn U f ∧ ∀ x, U x → ∀ y, U y → (E (f x) (f y) ↔ F x y)

def Bounded (U : Nodes) := ∃ M, ∀ x, U x → x < M

def All : Nodes := fun _ => True

/-- Loopless, with the forbidden subdiagrams omitted, and with the finite
extension property under embeddings fixing the designated old section. -/
structure Rich (b : Schedule) (E : Graph) : Prop where
  free : Free E
  legal : Legal b E All
  extend : ∀ F U (V : Nodes), Free F → Bounded U → Legal b F U →
    (∀ x, V x → U x) → (∀ x, V x → ∀ y, V y → (F x y ↔ E x y)) →
    ∃ f, Embeds F E U f ∧ ∀ x, V x → f x = x

variable {E F : Graph} {U : Nodes} {n m k i j x y : Nat} {v w : Row}

theorem atIndex (v : Row) (hi : i < n) : Hit n v (v i) := ⟨i,hi,rfl⟩

theorem single_false (x : Nat) : ¬ Single E x x := by
  rintro (⟨h,nh⟩|⟨h,nh⟩) <;> exact nh h

theorem exclusive (b : Both E x y) : ¬ Single E x y := by
  rintro (⟨_,nh⟩|⟨_,nh⟩)
  · exact nh b.2
  · exact nh b.1

theorem near_ne (hn : 4 ≤ n) (h : Near n i j) : i ≠ j := by
  unfold Near at h
  omega

theorem next_lt (hi : i < n) : next n i < n := by
  unfold next
  split <;> omega

theorem prev_lt (hi : i < n) : prev n i < n := by
  unfold prev
  split <;> omega

theorem near_next (hi : i < n) : Near n i (next n i) := by
  unfold next Near
  split <;> omega

theorem near_prev (hi : i < n) : Near n i (prev n i) := by
  unfold prev Near
  split <;> omega

theorem nb_different (hn : 4 ≤ n) (_hi : i < n) : next n i ≠ prev n i := by
  unfold next prev
  split <;> split <;> omega

theorem near_split (hi : i < n) (hj : j < n) (h : Near n i j) :
    j = next n i ∨ j = prev n i := by
  unfold Near at h
  unfold next prev
  split <;> split <;> omega

theorem near_dirs (hi : i < n) (hj : j < n) (h : Near n i j) :
    j = next n i ∨ i = next n j := by
  unfold Near at h
  unfold next
  split <;> split <;> omega

theorem no_return (hn : 4 ≤ n) (_hi : i < n) (_hj : j < n)
    (h : j = next n i) : i ≠ next n j := by
  unfold next at *
  split at h <;> split <;> omega

theorem Shape.inj (s : Shape E n v) (loop : Free E) (hi : i < n) (hj : j < n)
    (e : v i = v j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have a := s.2 i hi j hj ne
  by_cases h : Near n i j
  · have t := a.1 h
    rw [e] at t
    exact single_false _ t
  · have t := (a.2 h).1
    rw [e] at t
    exact loop _ t

theorem Shape.single (s : Shape E n v) (hi : i < n) (hj : j < n)
    (h : Near n i j) : Single E (v i) (v j) :=
  (s.2 i hi j hj (near_ne s.1 h)).1 h

theorem Shape.near (s : Shape E n v) (hi : i < n) (hj : j < n)
    (h : Single E (v i) (v j)) : Near n i j := by
  have ne : i ≠ j := by
    intro e
    subst j
    exact single_false _ h
  exact Classical.byContradiction fun miss => exclusive ((s.2 i hi j hj ne).2 miss) h

theorem Extra.disjoint (a : Extra E n v m w) (h : Free E) (hx : Hit n v x) :
    ¬ Hit m w x := by
  obtain ⟨i,hi,rfl⟩ := hx
  rintro ⟨j,hj,e⟩
  have t := (a.1 i hi j hj).1
  rw [e] at t
  exact h _ t

theorem Extra.inj (a : Extra E n v m w) (h : Free E) (hi : i < m) (hj : j < m)
    (e : w i = w j) : i = j := by
  apply Classical.byContradiction
  intro ne
  have t := (a.2 i hi j hj ne).1
  rw [e] at t
  exact h _ t

theorem length_le {s t : List Nat} (hs : s.Nodup) (h : s ⊆ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons x xs ih =>
    have nod := List.nodup_cons.mp hs
    have ex : x ∈ t := h (by simp)
    have sub : xs ⊆ t.erase x := by
      intro a ha
      have ne : a ≠ x := by
        intro eq
        subst a
        exact nod.1 ha
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem x ha))
    have l := ih nod.2 sub
    rw [List.length_erase_of_mem ex] at l
    cases t with
    | nil => exact False.elim (List.not_mem_nil ex)
    | cons y ys => simp only [List.length_cons] at *; omega

theorem nodup_image (s : List Nat) (hs : s.Nodup)
    (h : ∀ i ∈ s, ∀ j ∈ s, v i = v j → i = j) : (s.map v).Nodup := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons]
    have nod := List.nodup_cons.mp hs
    constructor
    · intro hh
      obtain ⟨z,hz,ez⟩ := List.mem_map.mp hh
      exact nod.1 ((h z (by simp [hz]) x (by simp) ez) ▸ hz)
    · exact ih nod.2 (fun i hi j hj => h i (by simp [hi]) j (by simp [hj]))

theorem hit_le (inj : ∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j)
    (sub : ∀ x, Hit n v x → Hit m w x) : n ≤ m := by
  have hn : ((List.range n).map v).Nodup :=
    nodup_image _ List.nodup_range
      (fun _ hi _ hj => inj (List.mem_range.mp hi) (List.mem_range.mp hj))
  have hh : (List.range n).map v ⊆ (List.range m).map w := by
    intro z hz
    simp only [List.mem_map, List.mem_range] at hz ⊢
    exact sub z hz
  simpa using length_le hn hh

theorem maximum (h : 0 < n) (v : Row) : ∃ z, Hit n v z ∧ ∀ x, Hit n v x → x ≤ z := by
  let s := (List.range n).map v
  have eq : ∀ x, x ∈ s ↔ Hit n v x := by simp [s, Hit]
  have ne : s ≠ [] := by
    intro t
    have l := congrArg List.length t
    simp [s] at l
    omega
  refine ⟨s.max ne, (eq _).mp (List.max_mem ne), ?_⟩
  intro z hz
  exact List.le_max_of_mem ((eq _).mpr hz)

theorem hit_bdd (n : Nat) (v : Row) : Bounded (Hit n v) := by
  by_cases h : 0 < n
  · obtain ⟨z,_,hz⟩ := maximum h v
    exact ⟨z+1, fun x hx => Nat.lt_succ_of_le (hz x hx)⟩
  · exact ⟨0, by rintro x ⟨i,hi,_⟩; omega⟩

end Logic.Frame
