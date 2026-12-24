import FrameLogic

/-!
The forbidden diagrams are irreducible in the support graph. This
file proves the free amalgamation step on bounded sets of labels.
-/
namespace Logic.Frame

variable {E F : Graph} {U V : Nodes} {n m l : Nat} {v w f : Row} {b : Schedule}

def Init (l : Nat) : Nodes := fun x => x < l

def Agree (F E : Graph) (U : Nodes) : Prop :=
  ∀ x, U x → ∀ y, U y → (F x y ↔ E x y)

def Touch (E : Graph) (x y : Nat) := x = y ∨ E x y ∨ E y x

theorem Shape.touch (s : Shape E n v) {x y} (hx : Hit n v x) (hy : Hit n v y) :
    Touch E x y := by
  obtain ⟨i,hi,rfl⟩ := hx
  obtain ⟨j,hj,rfl⟩ := hy
  by_cases ne : i = j
  · exact .inl (congrArg v ne)
  · by_cases a : Near n i j
    · rcases s.single hi hj a with u|u
      · exact .inr (.inl u.1)
      · exact .inr (.inr u.1)
    · exact .inr (.inl ((s.2 i hi j hj ne).2 a).1)

theorem Extra.touch (s : Shape E n v) (a : Extra E n v m w) {x y}
    (hx : scope n m v w x) (hy : scope n m v w y) : Touch E x y := by
  rcases hx with hx|⟨i,hi,rfl⟩ <;> rcases hy with hy|⟨j,hj,rfl⟩
  · exact s.touch hx hy
  · obtain ⟨i,hi,rfl⟩ := hx
    exact .inr (.inl (a.1 i hi j hj).1)
  · obtain ⟨j,hj,rfl⟩ := hy
    exact .inr (.inl (a.1 j hj i hi).2)
  · by_cases h : i = j
    · exact .inl (congrArg w h)
    · exact .inr (.inl (a.2 i hi j hj h).1)

theorem Embeds.extra (e : Embeds F E U f) (h : InScope U n v) (k : InScope U m w)
    (a : Extra F n v m w) : Extra E n (f ∘ v) m (f ∘ w) := by
  constructor
  · intro i hi j hj
    exact (e.both (h _ (atIndex v hi)) (k _ (atIndex w hj))).mpr (a.1 i hi j hj)
  · intro i hi j hj ne
    exact (e.both (k _ (atIndex w hi)) (k _ (atIndex w hj))).mpr (a.2 i hi j hj ne)

theorem restrict_legal (l : Legal b E V) (e : Embeds F E U f)
    (toV : ∀ x, U x → V (f x)) : Legal b F U := by
  intro n m v w t h k s a ext
  apply l n m (f ∘ v) (f ∘ w) t _ _ (e.shape h s) (e.active h a) (e.extra h k ext)
  · rintro x ⟨i,hi,rfl⟩
    exact toV _ (h _ (atIndex v hi))
  · rintro x ⟨i,hi,rfl⟩
    exact toV _ (k _ (atIndex w hi))

theorem agree_legal (l : Legal b E V) (h : Agree F E U) (sub : ∀ x, U x → V x) :
    Legal b F U := restrict_legal (f := id) l
      ⟨fun _ _ _ _ e => e,fun x hx y hy => (h x hx y hy).symm⟩ sub

theorem split_legal (a : Legal b E U) (c : Legal b E V)
    (s : ∀ x y, E x y → (U x ∧ U y) ∨ (V x ∧ V y)) : Legal b E All := by
  intro n m v w t _ _ ring act ext
  by_cases left : ∀ x, scope n m v w x → U x
  · exact a _ _ v w t (fun x h => left x (.inl h)) (fun x h => left x (.inr h))
      ring act ext
  · have out : ∃ x, scope n m v w x ∧ ¬U x := by
      apply Classical.byContradiction
      intro no
      exact left (fun x hx => Classical.byContradiction fun miss => no ⟨x,hx,miss⟩)
    obtain ⟨x,hx,miss⟩ := out
    have hv : V x := by
      rcases hx with base|extra
      · obtain ⟨y,_,e⟩ := act _ base
        exact ((s x y e.1).resolve_left (fun z => miss z.1)).1
      · obtain ⟨i,hi,rfl⟩ := extra
        have hn := ring.1
        exact ((s _ _ (ext.1 0 (by omega) i hi).2).resolve_left (fun z => miss z.1)).1
    have right : ∀ y, scope n m v w y → V y := by
      intro y hy
      rcases Extra.touch ring ext hx hy with e|e|e
      · exact e ▸ hv
      · exact ((s x y e).resolve_left (fun z => miss z.1)).2
      · exact ((s y x e).resolve_left (fun z => miss z.2)).1
    exact c _ _ v w t (fun y h => right y (.inl h)) (fun y h => right y (.inr h))
      ring act ext

/-- Keep the first l labels and shift the new labels of the other diagram. -/
noncomputable def place (l : Nat) (V : Nodes) : Row := by
  classical
  exact fun x => if V x then x else l+x

def undo (l : Nat) : Row := fun x => if x < l then x else x-l

def Copies (l : Nat) (V U : Nodes) : Nodes :=
  fun x => ∃ a, U a ∧ place l V a = x

theorem place_old {x} (l : Nat) (h : V x) : place l V x = x := by
  simp [place,h]

theorem place_lo {x} (h : place l V x < l) : V x := by
  apply Classical.byContradiction
  intro no
  simp [place,no] at h
  omega

theorem undo_place (h : ∀ x, V x → x < l) (x : Nat) :
    undo l (place l V x) = x := by
  by_cases a : V x
  · simp [undo,place,a,h _ a]
  · simp [undo,place,a,show ¬ l+x < l by omega]

def glue (l : Nat) (V U : Nodes) (E F : Graph) : Graph :=
  fun x y => (x < l ∧ y < l ∧ E x y) ∨
    ∃ i j, U i ∧ U j ∧ place l V i = x ∧ place l V j = y ∧ F i j

theorem glue_old (h : Agree F E V) : Agree (glue l V U E F) E (Init l) := by
  intro x hx y hy
  constructor
  · rintro (⟨_,_,e⟩|⟨i,j,_,_,rfl,rfl,e⟩)
    · exact e
    · have hi := place_lo hx
      have hj := place_lo hy
      rw [place_old _ hi,place_old _ hj]
      exact (h _ hi _ hj).mp e
  · exact fun e => .inl ⟨hx,hy,e⟩

theorem glue_new (h : Agree F E V) (hv : ∀ x, V x → x < l) :
    Embeds F (glue l V U E F) U (place l V) := by
  have inj : ∀ {x y}, place l V x = place l V y → x = y := by
    intro x y eq
    simpa only [undo_place hv] using congrArg (undo l) eq
  refine ⟨fun _ _ _ _ eq => inj eq, ?_⟩
  intro x hx y hy
  constructor
  · rintro (⟨i,j,e⟩ | ⟨i,j,_,_,p,q,r⟩)
    · have a := place_lo i
      have c := place_lo j
      rw [place_old _ a,place_old _ c] at e
      exact (h _ a _ c).mpr e
    · rwa [inj p, inj q] at r
  · exact fun e => .inr ⟨x,y,hx,hy,rfl,rfl,e⟩

theorem glue_legal (e : Legal b E (Init l)) (a : Legal b F U)
    (h : Agree F E V) (hv : ∀ x, V x → x < l) : Legal b (glue l V U E F) All := by
  have left := agree_legal e (glue_old (U := U) h) (fun _ x => x)
  have right : Legal b (glue l V U E F) (Copies l V U) := by
    apply restrict_legal (f := undo l) a
    · constructor
      · rintro x ⟨i,_,rfl⟩ y ⟨j,_,rfl⟩ same
        simp only [undo_place hv] at same
        rw [same]
      · rintro x ⟨i,hi,rfl⟩ y ⟨j,hj,rfl⟩
        rw [undo_place hv, undo_place hv]
        exact ((glue_new (U := U) h hv).2 _ hi _ hj).symm
    · rintro x ⟨i,hi,rfl⟩
      rw [undo_place hv]
      exact hi
  apply split_legal left right
  rintro x y (⟨hx,hy,_⟩|⟨i,j,hi,hj,p,q,_⟩)
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨⟨i,hi,p⟩,⟨j,hj,q⟩⟩

theorem glue_free (e : Free E) (a : Free F) (h : Agree F E V)
    (hv : ∀ x, V x → x < l) : Free (glue l V U E F) := by
  rintro x (⟨_,_,loop⟩|⟨i,j,hi,hj,p,q,r⟩)
  · exact e _ loop
  · have same := (glue_new (U := U) h hv).1 _ hi _ hj (p.trans q.symm)
    exact a i (by rwa [← same] at r)

end Logic.Frame
