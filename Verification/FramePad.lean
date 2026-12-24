import FramePaint

/-!
Complete the gaps around an inactive cycle; build such a cycle in any
rich graph. The frame on a tuple has pairwise positive requirements.
-/
namespace Logic.Frame

variable {E F : Graph} {U : Nodes} {n m k i j x y : Nat} {v w f : Row}
  {b : Schedule}

def Pad (E : Graph) (n : Nat) (v : Row) : Graph := fun x y =>
  (Hit n v x ∧ Hit n v y ∧ E x y) ∨
  (x ≠ y ∧ (¬ Hit n v x ∨ ¬ Hit n v y))

theorem pad_free (h : Free E) : Free (Pad E n v) := by
  rintro x (⟨_,_,e⟩|⟨ne,_⟩)
  · exact h x e
  · exact ne rfl

theorem pad_old (hx : Hit n v x) (hy : Hit n v y) :
    Pad E n v x y ↔ E x y := by simp [Pad,hx,hy]

theorem pad_new (h : ¬Hit n v y) (ne : x ≠ y) : Both (Pad E n v) x y :=
  ⟨.inr ⟨ne,.inr h⟩,.inr ⟨Ne.symm ne,.inl h⟩⟩

theorem pad_one (h : One (Pad E n v) x y) :
    Hit n v x ∧ Hit n v y ∧ One E x y := by
  rcases h with ⟨⟨hx,hy,e⟩|⟨ne,t⟩,neg⟩
  · exact ⟨hx,hy,e,fun a => neg (.inl ⟨hy,hx,a⟩)⟩
  · exact False.elim (neg (.inr ⟨Ne.symm ne, Or.symm t⟩))

theorem pad_legal (s : Shape E n v) (h : Free E) (miss : ¬Active E n v) :
    Legal b (Pad E n v) U := by
  intro k m z w _ _ _ ring a _
  have sub : InScope (Hit n v) k z := by
    intro x hx
    obtain ⟨_,_,one⟩ := a x hx
    exact (pad_one one).1
  have full := all_points s ring (pad_free h) sub (by
    intro x hx y hy one
    rcases one with p|p
    · exact .inl (pad_one p).2.2
    · exact .inr (pad_one p).2.2)
  exact miss (a.transport full sub (fun _ hx _ hy => pad_old (sub _ hx) (sub _ hy)))

theorem extend_pad (rich : Rich b E) (s : Shape E n v) (miss : ¬Active E n v)
    (m : Nat) : ∃ w, Extra E n v m w := by
  obtain ⟨M,bound⟩ := hit_bdd n v
  let u : Row := fun j => M+j
  let U : Nodes := fun x => Hit n v x ∨ Hit m u x
  have uv : Bounded U := bounded_union (hit_bdd n v) (hit_bdd m u)
  obtain ⟨f,e,fix⟩ := rich.extend (Pad E n v) U (Hit n v)
    (pad_free rich.free) uv (pad_legal s rich.free miss)
    (fun _ p => .inl p) (fun _ hx _ hy => pad_old hx hy)
  have out : ∀ j, ¬Hit n v (u j) := by
    intro j h
    have := bound _ h
    unfold u at this
    omega
  have vis : ∀ i, i < n → U (v i) := fun i hi => .inl (atIndex _ hi)
  have more : ∀ i, i < m → U (u i) := fun i hi => .inr (atIndex _ hi)
  refine ⟨f ∘ u, ?_, ?_⟩
  · intro i hi j hj
    have hx := atIndex v hi
    have ne : v i ≠ u j := fun eq => out j (eq ▸ hx)
    have eq := (e.both (vis i hi) (more j hj)).mpr (pad_new (out j) ne)
    rw [fix (v i) hx] at eq
    exact eq
  · intro i hi j hj ne
    exact (e.both (more i hi) (more j hj)).mpr (pad_new (out j)
      (by unfold u; omega))

theorem shape_witness (rich : Rich b E) (t : b n m) (s : Shape E n v) :
    ¬ Active E n v ↔ ∃ w, Extra E n v m w := by
  refine ⟨fun miss => extend_pad rich s miss m, ?_⟩
  rintro ⟨w,a⟩ active
  exact rich.legal n m v w t (fun _ _ => trivial) (fun _ _ => trivial) s active a

/- A legal initial ring orienting every single pair by the natural order. -/
def Up (n : Nat) : Graph := fun x y => x ≠ y ∧ (x < y ∨ ¬ Near n x y)

theorem up_free : Free (Up n) := fun _ a => a.1 rfl

theorem near_symm (h : Near n x y) : Near n y x := by
  unfold Near at *
  omega

theorem up_shape (h : 4 ≤ n) : Shape (Up n) n id := by
  refine ⟨h, ?_⟩
  intro i hi j hj ne
  constructor
  · intro near
    have rev := near_symm near
    by_cases lt : i < j
    · exact Or.inl ⟨⟨ne,.inl lt⟩,
        fun p => p.2.elim (fun bad => Nat.lt_asymm lt bad) (fun miss => miss rev)⟩
    · exact Or.inr ⟨⟨Ne.symm ne, .inl (show j < i by omega)⟩,
        fun p => p.2.elim lt (fun miss => miss near)⟩
  · intro no
    have rev : ¬ Near n j i := fun a => no (near_symm a)
    exact ⟨⟨ne,.inr no⟩,⟨Ne.symm ne,.inr rev⟩⟩

theorem up_legal : Legal b (Up n) U := by
  intro k t w z _ _ _ s a _
  have inc : ∀ x y, One (Up n) x y → x+1 ≠ 0 → x+1 < y+1 := by
    rintro x y ⟨⟨ne,lt|other⟩,neg⟩ _
    · omega
    · exact False.elim (neg ⟨Ne.symm ne,.inr (fun h => other (near_symm h))⟩)
  have h : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 4) s.1
  have impossible := a.top s.1 (fun i => i+1) inc _ (atIndex w h)
  exact Nat.succ_ne_zero _ impossible

theorem has_frame (rich : Rich b E) (hn : 4 ≤ n) :
    ∃ v, Shape E n v ∧ ¬Active E n v := by
  obtain ⟨f,e,_⟩ := rich.extend (Up n) (Hit n id) (fun _ => False)
    up_free (hit_bdd n id) up_legal (fun _ h => False.elim h)
    (fun _ h => False.elim h)
  refine ⟨f ∘ id, e.shape (fun _ h => h) (up_shape hn), ?_⟩
  intro a
  have hi : n-1 < n := by omega
  obtain ⟨_,⟨j,hj,rfl⟩,one⟩ := a _ (atIndex (f ∘ id) hi)
  have back : One (Up n) (n-1) j :=
    (e.one (atIndex id hi) (atIndex id hj)).mp one
  rcases back with ⟨⟨ne,lt|other⟩,neg⟩
  · omega
  · exact neg ⟨Ne.symm ne,.inr (fun h => other (near_symm h))⟩

end Logic.Frame
