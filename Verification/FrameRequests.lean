import FrameGlue

/-! A finite list of all extension requests up to a given width, and
a finite extension realizing every compatible one over its old labels. -/
namespace Logic.Frame
noncomputable section

variable {b : Schedule} {n : Nat}

def predicates {α : Type} : List α → List (α → Prop)
  | [] => [fun _ => False]
  | x::xs => let ps := predicates xs
             ps ++ ps.map fun p y => y = x ∨ p y

theorem all_predicates {α : Type} (s : List α) (p : α → Prop) (inside : ∀ x, p x → x ∈ s) :
    p ∈ predicates s := by
  induction s generalizing p with
  | nil =>
    have e : p = fun _ => False := by
      funext x
      exact propext ⟨fun h => List.not_mem_nil (inside x h), False.elim⟩
    rw [e]
    simp [predicates]
  | cons x xs ih =>
    rw [predicates,List.mem_append]
    by_cases hx : p x
    · let q : α → Prop := fun y => p y ∧ y ≠ x
      have hq : ∀ y, q y → y ∈ xs := by
        intro y h
        exact (List.mem_cons.mp (inside y h.1)).resolve_left h.2
      right
      refine List.mem_map.mpr ⟨q, ih q hq, ?_⟩
      funext y
      apply propext
      constructor
      · rintro (e|h)
        · exact e.symm ▸ hx
        · exact h.1
      · intro h
        by_cases eq : y = x
        · exact .inl eq
        · exact .inr ⟨h,eq⟩
    · left
      refine ih p (fun y h => (List.mem_cons.mp (inside y h)).resolve_left ?_)
      intro eq
      exact hx (eq ▸ h)

structure Request where
  base : Nodes
  fixed : Nodes
  rel : Graph

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun x => (List.range n).map fun y => (x,y)

def requests (n : Nat) : List Request :=
  (predicates (List.range n)).flatMap fun u =>
  (predicates (List.range n)).flatMap fun a =>
  (predicates (pairs n)).map fun r => ⟨u,a,fun i j => r (i,j)⟩

theorem in_requests (U V : Nodes) (F : Graph)
    (ub : ∀ x, U x → x < n) (sub : ∀ x, V x → U x)
    (small : ∀ i j, F i j → U i ∧ U j) :
    Request.mk U V F ∈ requests n := by
  have u := all_predicates (List.range n) U (fun x h => List.mem_range.mpr (ub x h))
  have a := all_predicates (List.range n) V (fun x h => List.mem_range.mpr (ub x (sub x h)))
  let r : Nat × Nat → Prop := fun p => F p.1 p.2
  have m : ∀ p, r p → p ∈ pairs n := by
    rintro ⟨x,y⟩ e
    obtain ⟨ex,ey⟩ := small x y e
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (ub x ex),
      List.mem_map.mpr ⟨y,List.mem_range.mpr (ub y ey), rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨U, u, List.mem_flatMap.mpr ⟨V,a,
    List.mem_map.mpr ⟨r, all_predicates (pairs n) r m, rfl⟩⟩⟩

structure Stage (b : Schedule) where
  size : Nat
  rel : Graph
  free : Free rel
  ok : Legal b rel All

def Refines (A B : Stage b) :=
  A.size ≤ B.size ∧ Agree B.rel A.rel (Init A.size)

theorem refl_stage (A : Stage b) : Refines A A :=
  ⟨Nat.le_refl _, fun _ _ _ _ => Iff.rfl⟩

theorem Refines.trans {A B C : Stage b} (ab : Refines A B) (bc : Refines B C) :
    Refines A C :=
  ⟨Nat.le_trans ab.1 bc.1,fun x hx y hy =>
    (bc.2 x (Nat.lt_of_lt_of_le hx ab.1) y (Nat.lt_of_lt_of_le hy ab.1)).trans
      (ab.2 _ hx _ hy)⟩

def Fits (n : Nat) (A : Stage b) (r : Request) : Prop :=
  (∀ x, r.base x → x < n) ∧ (∀ x, r.fixed x → r.base x) ∧
  Free r.rel ∧ Legal b r.rel r.base ∧ Agree r.rel A.rel r.fixed

def Answered (n : Nat) (A : Stage b) (r : Request) : Prop :=
  Fits n A r →
    ∃ f, Embeds r.rel A.rel r.base f ∧ (∀ x, r.fixed x → f x = x) ∧
      ∀ x, r.base x → f x < A.size

theorem fits_back {A B : Stage b} {r : Request} (size : n ≤ A.size) (ab : Refines A B)
    (h : Fits n B r) : Fits n A r := by
  obtain ⟨bound,sub,e,l,ok⟩ := h
  refine ⟨bound,sub,e,l,?_⟩
  intro x hx y hy
  have base : ∀ x, r.fixed x → Init A.size x :=
    fun z hz => Nat.lt_of_lt_of_le (bound z (sub z hz)) size
  exact (ok x hx y hy).trans (ab.2 _ (base _ hx) _ (base _ hy))

theorem Answered.advance {A B : Stage b} {r : Request} (a : Answered n A r)
    (size : n ≤ A.size) (ab : Refines A B) : Answered n B r := by
  intro good
  obtain ⟨f,e,fix,width⟩ := a (fits_back size ab good)
  refine ⟨f,⟨e.1,?_⟩,fix,fun x h => Nat.lt_of_lt_of_le (width x h) ab.1⟩
  intro x hx y hy
  exact (ab.2 _ (width x hx) _ (width y hy)).trans (e.2 x hx y hy)

theorem one_answer (A : Stage b) (r : Request) (size : n ≤ A.size) :
    ∃ B, Refines A B ∧ Answered n B r := by
  by_cases good : Fits n A r
  · obtain ⟨bound,sub,free,ok,agree⟩ := good
    have hv : ∀ x, r.fixed x → x < A.size :=
      fun x hx => Nat.lt_of_lt_of_le (bound x (sub _ hx)) size
    have old : Legal b A.rel (Init A.size) :=
      agree_legal A.ok (fun _ _ _ _ => Iff.rfl) (fun _ _ => trivial)
    let B : Stage b := ⟨A.size+n,glue A.size r.fixed r.base A.rel r.rel,
      glue_free A.free free agree hv,glue_legal old ok agree hv⟩
    refine ⟨B,⟨Nat.le_add_right _ _,glue_old agree⟩,
      fun _ => ⟨place A.size r.fixed,glue_new agree hv,
        fun _ hx => place_old _ hx,?_⟩⟩
    intro x hx
    have small := bound x hx
    change place A.size r.fixed x < A.size+n
    by_cases h : r.fixed x
    · rw [place_old _ h]
      omega
    · simp [place,h,small]
  · exact ⟨A,refl_stage A,fun yes => False.elim (good yes)⟩

theorem solve_list (rs : List Request) (A : Stage b) (size : n ≤ A.size) :
    ∃ B, Refines A B ∧ ∀ r ∈ rs, Answered n B r := by
  induction rs generalizing A with
  | nil => exact ⟨A,refl_stage A,by simp⟩
  | cons r rs ih =>
    obtain ⟨B,ab,solved⟩ := one_answer A r size
    have big := Nat.le_trans size ab.1
    obtain ⟨C,bc,rest⟩ := ih B big
    refine ⟨C,ab.trans bc,?_⟩
    intro s member
    rcases List.mem_cons.mp member with h|h
    · subst s
      exact solved.advance big bc
    · exact rest s h

theorem step_exists (n : Nat) (A : Stage b) :
    ∃ B, Refines A B ∧ n ≤ B.size ∧ ∀ r ∈ requests n, Answered n B r := by
  let A' : Stage b := { A with size := A.size+n }
  have sub : Refines A A' := ⟨Nat.le_add_right _ _,fun _ _ _ _ => Iff.rfl⟩
  have size : n ≤ A'.size := Nat.le_add_left _ _
  obtain ⟨B,ab,sol⟩ := solve_list (requests n) A' size
  exact ⟨B,sub.trans ab,Nat.le_trans size ab.1,sol⟩

end
end Logic.Frame
