import FrameDiagonal

/-! The directed-cycle reading of Active and the exact running-time bound. -/
namespace Logic.Frame
open Logic.Counter

theorem Shape.directed {E : Graph} {n : Nat} {v : Row} (s : Shape E n v) :
    Active E n v ↔
      (∀ i, i < n → One E (v i) (v (next n i))) ∨
      (∀ i, i < n → One E (v (next n i)) (v i)) := by
  constructor
  · intro a
    by_cases h : ∃ i, i < n ∧ One E (v i) (v (next n i))
    · left
      refine run_around (fun i => One E (v i) (v (next n i))) s.1 ?_ h
      intro i hi d
      have ht := next_lt hi
      obtain ⟨y,hy,e⟩ := a _ (atIndex v ht)
      rcases s.index ht hy (.inl e) with eq|eq
      · exact eq ▸ e
      · have z : prev n (next n i) = i := by
          unfold prev next
          split <;> split <;> omega
        rw [eq,z] at e
        exact False.elim (d.2 e.1)
    · right
      intro i hi
      rcases s.single hi (next_lt hi) (near_next hi) with e|e
      · exact False.elim (h ⟨i,hi,e⟩)
      · exact e
  · rintro (h|h) x ⟨i,hi,rfl⟩
    · exact ⟨_,atIndex v (next_lt hi),h i hi⟩
    · have z : next n (prev n i) = i := by
        unfold next prev
        split <;> split <;> omega
      exact ⟨_,atIndex v (prev_lt hi),by simpa only [z] using h _ (prev_lt hi)⟩

theorem time_bound {frag : Fragment} (inc : ExtendsPP frag) (i t : Nat) :
    (∃ r, r ≤ t ∧ ∃ p : Matrix (i+5) r, frag p ∧ Defines delta p) ↔
      ∃ u, u < t ∧ finished (program i) i u = true := by
  have h := exact_schedule (holdsB diagonal) (n := i+5) (by omega) t
  constructor
  · rintro ⟨r,le,p,_,d⟩
    obtain ⟨k,hk,ok⟩ := h.1.mp ⟨r,le,p,d⟩
    cases k with
    | zero => simp [holdsB,diagonal,show i+5 ≠ 4 by omega] at ok
    | succ u => exact ⟨u,hk,(at_time i u).mp ok⟩
  · rintro ⟨u,hu,ok⟩
    obtain ⟨r,le,p,g,d⟩ := h.2.mpr ⟨u+1,hu,(at_time i u).mpr ok⟩
    exact ⟨r,le,p,inc p g,d⟩

end Logic.Frame
