import FrameCycle

/-!
Reorient a designated cycle consistently, and order all remaining
single pairs outwards. No directed cycle uses an outside point.
-/
namespace Logic.Frame

variable {E F : Graph} {U : Nodes} {n m k i j x y : Nat} {v w f : Row}
  {b : Schedule}

/-- Orient the ring forwards, independently of its previous signs. -/
def Turn (n : Nat) (v : Row) (x y : Nat) : Prop :=
  (∃ i, i < n ∧ v i = x ∧ v (next n i) = y) ∨
  (¬ Hit n v y ∧ (Hit n v x ∨ x < y))

theorem turn_at (s : Shape E n v) (h : Free E) (hi : i < n) (hj : j < n) :
    Turn n v (v i) (v j) ↔ j = next n i := by
  constructor
  · rintro (⟨a,ha,ei,ej⟩|⟨none,_⟩)
    · have := s.inj h ha hi ei
      subst a
      exact s.inj h hj (next_lt hi) ej.symm
    · exact False.elim (none (atIndex v hj))
  · rintro rfl
    exact Or.inl ⟨i, hi, rfl, rfl⟩

theorem turn_dichotomy (s : Shape E n v) (h : Free E) (one : Single E x y) :
    (Turn n v x y ∧ ¬Turn n v y x) ∨ (Turn n v y x ∧ ¬Turn n v x y) := by
  by_cases hx : Hit n v x
  · by_cases hy : Hit n v y
    · obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨c,hc,rfl⟩ := hy
      rw [turn_at s h ha hc, turn_at s h hc ha]
      rcases near_dirs ha hc (s.near ha hc one) with e | e
      · exact .inl ⟨e, no_return s.1 ha hc e⟩
      · exact .inr ⟨e, no_return s.1 hc ha e⟩
    · refine .inl ⟨.inr ⟨hy,.inl hx⟩, ?_⟩
      rintro (⟨a,ha,ey,_⟩|⟨no,_⟩)
      · exact hy ⟨a,ha,ey⟩
      · exact no hx
  · by_cases hy : Hit n v y
    · refine .inr ⟨.inr ⟨hx,.inl hy⟩, ?_⟩
      rintro (⟨a,ha,ex,_⟩|⟨no,_⟩)
      · exact hx ⟨a,ha,ex⟩
      · exact no hy
    · have ne : x ≠ y := by
        intro eq
        subst y
        exact single_false x one
      have xy : Turn n v x y ↔ x < y := by
        simp [Turn,hx,hy]
        intro a ha e _
        exact False.elim (hx ⟨a,ha,e⟩)
      have yx : Turn n v y x ↔ y < x := by
        simp [Turn,hx,hy]
        intro a ha e _
        exact False.elim (hy ⟨a,ha,e⟩)
      rw [xy,yx]
      omega

def Paint (E : Graph) (n : Nat) (v : Row) : Graph :=
  fun x y => Both E x y ∨ (Single E x y ∧ Turn n v x y)

theorem paint_free (h : Free E) : Free (Paint E n v) := by
  rintro x (⟨loop,_⟩|⟨one,_⟩)
  · exact h x loop
  · exact single_false _ one

theorem paint_both (s : Shape E n v) (h : Free E) :
    Both (Paint E n v) x y ↔ Both E x y := by
  constructor
  · rintro ⟨u,w⟩
    rcases u with two|⟨one,xy⟩
    · exact two
    · rcases w with two | ⟨_,yx⟩
      · exact two.symm
      · exact False.elim ((turn_dichotomy s h one).elim (fun t => t.2 yx) (fun t => t.2 xy))
  · intro p
    exact ⟨.inl p, .inl p.symm⟩

theorem paint_one (one : Single E x y) (t : Turn n v x y) (u : ¬Turn n v y x) :
    One (Paint E n v) x y := by
  refine ⟨.inr ⟨one,t⟩, ?_⟩
  rintro (two|⟨_,bad⟩)
  · exact exclusive (And.symm two) one
  · exact u bad

theorem paint_single (s : Shape E n v) (h : Free E) :
    Single (Paint E n v) x y ↔ Single E x y := by
  constructor
  · rintro (⟨two|⟨e,_⟩,miss⟩|⟨two|⟨e,_⟩,miss⟩)
    · exact False.elim (miss (.inl (And.symm two)))
    · exact e
    · exact False.elim (miss (.inl (And.symm two)))
    · exact Or.symm e
  · intro one
    rcases turn_dichotomy s h one with ⟨t,u⟩ | ⟨t,u⟩
    · exact .inl (paint_one one t u)
    · exact .inr (paint_one (Or.symm one) t u)

theorem paint_shape (s : Shape E n v) (h : Free E) : Shape (Paint E n v) n v := by
  refine ⟨s.1, ?_⟩
  intro i hi j hj ne
  rw [paint_single s h, paint_both s h]
  exact s.2 i hi j hj ne

theorem paint_active (s : Shape E n v) (h : Free E) : Active (Paint E n v) n v := by
  rintro z ⟨a,ha,rfl⟩
  have ht := next_lt ha
  refine ⟨_,atIndex v ht, paint_one (s.single ha ht (near_next ha)) ?_ ?_⟩
  · exact (turn_at s h ha ht).mpr rfl
  · rw [turn_at s h ht ha]
    exact no_return s.1 ha ht rfl

theorem paint_inside (a : Active (Paint E n v) k w) (hk : 4 ≤ k) :
    InScope (Hit n v) k w := by
  classical
  let r := fun z => if Hit n v z then 0 else z+1
  have inc : ∀ x y, One (Paint E n v) x y → r x ≠ 0 → r x < r y := by
    intro x y one nz
    have hx : ¬ Hit n v x := by
      intro inside
      exact nz (by simp [r,inside])
    rcases one with ⟨two|⟨_,turn⟩,neg⟩
    · exact False.elim (neg (.inl (And.symm two)))
    · rcases turn with ⟨i,hi,ei,_⟩|⟨hy,lt⟩
      · exact False.elim (hx ⟨i,hi,ei⟩)
      · have := lt.resolve_left hx
        simpa [r,hx,hy] using this
  intro z hz
  have zero := a.top hk r inc z hz
  by_cases h : Hit n v z
  · exact h
  · simp [r,h] at zero

/-- The sole possible forbidden frame is the full base and each one
of its extra points costs a different additional variable. -/
theorem paint_legal (s : Shape E n v) (h : Free E)
    (short : ∀ m', b n m' → m < m') :
    Legal b (Paint E n v) (fun x => Hit n v x ∨ Hit m w x) := by
  intro k t z u bt _ hu ring act extra
  have inside := paint_inside act ring.1
  have vis : ∀ x, Hit k z x → ∀ y, Hit k z y →
      Single (Paint E n v) x y → Single E x y :=
    fun _ _ _ _ p => (paint_single s h).mp p
  have loop : Free (Paint E n v) := paint_free h
  have full := all_points s ring loop inside vis
  have eq := same_size s ring h loop inside vis
  have outside : InScope (Hit m w) t u := by
    intro x hx
    rcases hu x hx with base | added
    · exact False.elim (extra.disjoint loop (full x base) hx)
    · exact added
  have le := hit_le (fun _ _ => extra.inj loop) outside
  subst k
  exact Nat.not_lt_of_ge le (short t bt)

end Logic.Frame
