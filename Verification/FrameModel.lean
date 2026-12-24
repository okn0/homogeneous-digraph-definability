import FrameRequests

/-!
Construction on the natural numbers. The union realizes every legal
finite request, so the witness-count theorem now has an actual model.
No model-existence assumption is used.
-/
namespace Logic.Frame
noncomputable section

variable {b : Schedule} {n k : Nat}

def stages (b : Schedule) : Nat → Stage b
  | 0 => ⟨0,Up 4,up_free,up_legal⟩
  | n+1 => Classical.choose (step_exists (n+1) (stages b n))

theorem stage_step (b : Schedule) (n : Nat) :
    Refines (stages b n) (stages b (n+1)) ∧ n+1 ≤ (stages b (n+1)).size ∧
      ∀ r ∈ requests (n+1), Answered (n+1) (stages b (n+1)) r := by
  simp only [stages]
  exact Classical.choose_spec (step_exists (n+1) (stages b n))

theorem big_stage (b : Schedule) (n : Nat) : n ≤ (stages b n).size := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact (stage_step b n).2.1

theorem stages_refine (b : Schedule) (h : n ≤ k) : Refines (stages b n) (stages b k) := by
  induction k with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact refl_stage _
  | succ k ih =>
    by_cases e : n = k+1
    · subst n
      exact refl_stage _
    · exact (ih (by omega)).trans (stage_step b k).1

def model (b : Schedule) : Graph := fun x y => (stages b (x+y+1)).rel x y

theorem model_agree (b : Schedule) (n : Nat) :
    Agree (model b) (stages b n).rel (Init (stages b n).size) := by
  intro x hx y hy
  unfold model
  by_cases h : n ≤ x+y+1
  · exact (stages_refine b h).2 _ hx _ hy
  · have size := big_stage b (x+y+1)
    exact ((stages_refine b (show x+y+1 ≤ n by omega)).2 x
      (show x < (stages b (x+y+1)).size by omega) y
      (show y < (stages b (x+y+1)).size by omega)).symm

theorem model_free (b : Schedule) : Free (model b) :=
  fun x h => (stages b (x+x+1)).free _ h

theorem model_legal (b : Schedule) : Legal b (model b) All := by
  intro n m v w t _ _ s a extra
  obtain ⟨r,hr⟩ := bounded_union (hit_bdd n v) (hit_bdd m w)
  have l := agree_legal (stages b r).ok (model_agree b r) (fun _ _ => trivial)
  exact l n m v w t (fun x hx => Nat.lt_of_lt_of_le (hr x (.inl hx)) (big_stage b r))
    (fun x hx => Nat.lt_of_lt_of_le (hr x (.inr hx)) (big_stage b r)) s a extra

theorem model_rich (b : Schedule) : Rich b (model b) := by
  refine ⟨model_free b,model_legal b,?_⟩
  intro F U V loop bounded ok sub agree
  obtain ⟨n,h⟩ := bounded
  let r : Request := ⟨U,V,fun x y => U x ∧ U y ∧ F x y⟩
  have small : ∀ x, U x → x < n+1 := fun x hx => Nat.lt_succ_of_lt (h x hx)
  have a : Agree r.rel F U := by
    intro x hx y hy
    exact ⟨(fun p => p.2.2), fun p => ⟨hx,hy,p⟩⟩
  have membership : r ∈ requests (n+1) :=
    in_requests U V r.rel small sub (fun _ _ p => ⟨p.1,p.2.1⟩)
  have fit : Fits (n+1) (stages b (n+1)) r := by
    refine ⟨small,sub,(fun x e => loop x e.2.2),agree_legal ok a (fun _ u => u),?_⟩
    intro x hx y hy
    have bound : ∀ i, V i → Init (stages b (n+1)).size i :=
      fun i hi => Nat.lt_of_lt_of_le (small i (sub i hi)) (big_stage b (n+1))
    exact ((a _ (sub x hx) _ (sub y hy)).trans (agree _ hx _ hy)).trans
      (model_agree b (n+1) _ (bound _ hx) _ (bound _ hy))
  obtain ⟨f,e,fix,range⟩ := (stage_step b n).2.2 r membership fit
  refine ⟨f,⟨e.1,?_⟩,fix⟩
  intro x hx y hy
  exact ((model_agree b (n+1) _ (range _ hx) _ (range _ hy)).trans
    (e.2 x hx y hy)).trans (a _ hx _ hy)

/-- The schedule may be arbitrary, with no effectiveness hypothesis. -/
theorem exact_schedule (b : Schedule) (hn : 4 ≤ n) (m : Nat) :
    ((∃ r, r ≤ m ∧ ∃ p : Matrix n r, Defines (model b) p) ↔ ∃ r, r ≤ m ∧ b n r) ∧
    ((∃ r, r ≤ m ∧ ∃ p : Matrix n r, PP p ∧ Defines (model b) p) ↔
      ∃ r, r ≤ m ∧ b n r) := bounded_iff (model_rich b) hn m

theorem definable_iff_scheduled (b : Schedule) (hn : 4 ≤ n) :
    ((∃ r, ∃ p : Matrix n r, Defines (model b) p) ↔ ∃ r, b n r) ∧
    ((∃ r, ∃ p : Matrix n r, PP p ∧ Defines (model b) p) ↔ ∃ r, b n r) := by
  constructor
  · constructor
    · rintro ⟨r,p,d⟩
      obtain ⟨t,_,h⟩ := (exact_schedule b hn r).1.mp ⟨r,Nat.le_refl _,p,d⟩
      exact ⟨t,h⟩
    · rintro ⟨r,h⟩
      exact ⟨r,certificate n r,(upper (model_rich b) hn h).2⟩
  · constructor
    · rintro ⟨r,p,pp,d⟩
      obtain ⟨t,_,h⟩ := (exact_schedule b hn r).2.mp ⟨r,Nat.le_refl _,p,pp,d⟩
      exact ⟨t,h⟩
    · rintro ⟨r,h⟩
      exact ⟨r,certificate n r,upper (model_rich b) hn h⟩

end
end Logic.Frame
