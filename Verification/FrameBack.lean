import FrameModel

/-! Finite partial isomorphisms as relations. -/
namespace Logic.Frame
noncomputable section

def Carries (E p : Graph) : Prop :=
  ∀ x y, p x y → ∀ i j, p i j →
    (x = i ↔ y = j) ∧ (E x i ↔ E y j)

structure Match (E : Graph) where
  r : Graph
  small : ∃ t, ∀ x y, r x y → x < t ∧ y < t
  law : Carries E r

variable {E : Graph} {b : Schedule} {x y i j : Nat}

def Match.swap (p : Match E) : Match E where
  r x y := p.r y x
  small := by
    obtain ⟨n,hn⟩ := p.small
    exact ⟨n,fun _ _ h => (hn _ _ h).symm⟩
  law := by
    intro x y e i j h
    have a := p.law _ _ e _ _ h
    exact ⟨a.1.symm,a.2.symm⟩

def Match.ran (p : Match E) : Nodes := fun y => ∃ x, p.r x y

def pre (p : Match E) (x : Nat) : Row := by
  classical
  exact fun y => if h : p.ran y then Classical.choose h else x

theorem pre_known (p : Match E) {i j} (a : p.r i j) (x : Nat) : pre p x j = i := by
  have ok : p.ran j := ⟨i,a⟩
  have rt : p.r (pre p x j) j := by
    simp only [pre,dif_pos ok]
    exact Classical.choose_spec ok
  exact (p.law _ _ rt _ _ a).1.mpr rfl

theorem pre_other (p : Match E) (x : Nat) (h : ¬p.ran y) : pre p x y = x := by
  simp [pre,h]

theorem pre_inj (p : Match E) (x : Nat) (miss : ∀ y, ¬p.r x y)
    (z : Nat) (newz : ¬p.ran z) :
    ActsOn (fun y => p.ran y ∨ y = z) (pre p x) := by
  intro i hi j hj eq
  rcases hi with ⟨a,ha⟩|rfl <;> rcases hj with ⟨c,hc⟩|rfl
  · rw [pre_known p ha,pre_known p hc] at eq
    exact (p.law _ _ ha _ _ hc).1.mp eq
  · rw [pre_known p ha,pre_other p x newz] at eq
    exact False.elim (miss i (eq ▸ ha))
  · rw [pre_other p x newz,pre_known p hc] at eq
    exact False.elim (miss j (eq.symm ▸ hc))
  · rfl

theorem extend_pair (rich : Rich b E) (p : Match E) (x : Nat)
    (miss : ∀ y, ¬p.r x y) :
    ∃ y, ¬p.ran y ∧ ∀ i j, p.r i j → (E x i ↔ E y j) ∧ (E i x ↔ E j y) := by
  obtain ⟨z,hz⟩ := p.small
  have outside : ¬p.ran z := by
    rintro ⟨i,hi⟩
    exact Nat.lt_irrefl _ (hz _ _ hi).2
  let U : Nodes := fun y => p.ran y ∨ y = z
  let F : Graph := fun i j => E (pre p x i) (pre p x j)
  have inside : ∀ y, p.ran y → U y := fun _ h => .inl h
  have here : U z := .inr rfl
  have size : Bounded U := by
    refine ⟨z+1,?_⟩
    rintro j (⟨i,hi⟩|rfl)
    · exact Nat.lt_succ_of_lt (hz _ _ hi).2
    · exact Nat.lt_succ_self _
  have e : Embeds F E U (pre p x) :=
    ⟨pre_inj p x miss z outside,fun _ _ _ _ => Iff.rfl⟩
  have legal := restrict_legal rich.legal e (fun _ _ => trivial)
  have same : Agree F E p.ran := by
    rintro j ⟨i,hi⟩ l ⟨k,hk⟩
    unfold F
    rw [pre_known p hi, pre_known p hk]
    exact (p.law _ _ hi _ _ hk).2
  obtain ⟨f,hf,fix⟩ := rich.extend F U p.ran (fun _ a => rich.free _ a)
    size legal inside same
  refine ⟨f z,?_,?_⟩
  · intro y
    have eq := hf.1 z here (f z) (inside _ y) (fix _ y).symm
    exact outside (eq.symm ▸ y)
  · intro i j h
    have hj : p.ran j := ⟨i,h⟩
    have a := hf.2 z here _ (inside _ hj)
    have c := hf.2 _ (inside _ hj) z here
    unfold F at a c
    rw [pre_other p x outside,pre_known p h,fix _ hj] at a c
    exact ⟨a.symm,c.symm⟩

def Longer (p q : Match E) := ∀ i j, p.r i j → q.r i j

theorem extend_left (rich : Rich b E) (p : Match E) (x : Nat) :
    ∃ q : Match E, Longer p q ∧ ∃ y, q.r x y := by
  by_cases has : ∃ y, p.r x y
  · exact ⟨p,fun _ _ h => h,has⟩
  have miss : ∀ y, ¬p.r x y := fun y h => has ⟨y,h⟩
  obtain ⟨y,absent,good⟩ := extend_pair rich p x miss
  let r : Graph := fun a c => p.r a c ∨ (a=x ∧ c=y)
  have sm : ∃ t, ∀ i j, r i j → i<t ∧ j<t := by
    obtain ⟨s,h⟩ := p.small
    refine ⟨s+x+y+1,?_⟩
    rintro i j (old|⟨rfl,rfl⟩)
    · have := h _ _ old
      omega
    · omega
  have law : Carries E r := by
    intro i j ij k l kl
    rcases ij with h | ⟨rfl,rfl⟩ <;> rcases kl with a|⟨e,g⟩
    · exact p.law _ _ h _ _ a
    · subst k l
      exact ⟨⟨fun eq => False.elim (miss _ (eq ▸ h)),
        fun eq => False.elim (absent ⟨_,eq ▸ h⟩)⟩,(good _ _ h).2⟩
    · exact ⟨⟨fun eq => False.elim (miss _ (eq.symm ▸ a)),
        fun eq => False.elim (absent ⟨_,eq.symm ▸ a⟩)⟩,(good _ _ a).1⟩
    · subst k l
      exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,iff_of_false (rich.free _) (rich.free _)⟩
  exact ⟨⟨r,sm,law⟩,fun _ _ h => .inl h, y, .inr ⟨rfl,rfl⟩⟩

theorem extend_both (rich : Rich b E) (p : Match E) (k : Nat) :
    ∃ q : Match E, Longer p q ∧ (∃ y, q.r k y) ∧ ∃ x, q.r x k := by
  obtain ⟨u,a,y,h⟩ := extend_left rich p k
  obtain ⟨v,c,x,g⟩ := extend_left rich u.swap k
  exact ⟨v.swap,fun i j e => c j i (a i j e),⟨y,c _ _ h⟩,x,g⟩

def chain (rich : Rich b E) (p : Match E) : Nat → Match E
  | 0 => p
  | n+1 => Classical.choose (extend_both rich (chain rich p n) n)

theorem chain_step (rich : Rich b E) (p : Match E) (n : Nat) :
    Longer (chain rich p n) (chain rich p (n+1)) ∧
    (∃ y, (chain rich p (n+1)).r n y) ∧ ∃ x, (chain rich p (n+1)).r x n := by
  simp only [chain]
  exact Classical.choose_spec (extend_both rich (chain rich p n) n)

theorem chain_inc (rich : Rich b E) (p : Match E) {i j} (h : i ≤ j) :
    Longer (chain rich p i) (chain rich p j) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact fun _ _ a => a
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact fun _ _ a => a
    · exact fun x y a => (chain_step rich p j).1 x y (ih (by omega) x y a)

def Homogeneous (E : Graph) : Prop := ∀ p : Match E, ∃ f,
  Embeds E E All f ∧ (∀ y, ∃ x, f x = y) ∧ ∀ x y, p.r x y → f x = y

theorem rich_homogeneous (rich : Rich b E) : Homogeneous E := by
  intro p
  let r : Graph := fun x y => ∃ k, (chain rich p k).r x y
  have total : ∀ x, ∃ y, r x y := by
    intro x
    obtain ⟨y,h⟩ := (chain_step rich p x).2.1
    exact ⟨y,x+1,h⟩
  have hits : ∀ y, ∃ x, r x y := by
    intro y
    obtain ⟨x,h⟩ := (chain_step rich p y).2.2
    exact ⟨x,y+1,h⟩
  have law : Carries E r := by
    rintro x y ⟨i,hi⟩ a c ⟨j,hj⟩
    exact (chain rich p (i+j)).law _ _ (chain_inc rich p (Nat.le_add_right i j) _ _ hi)
      _ _ (chain_inc rich p (Nat.le_add_left j i) _ _ hj)
  let f : Row := fun x => Classical.choose (total x)
  have known : ∀ x, r x (f x) := fun x => Classical.choose_spec (total x)
  have unique : ∀ x y, r x y → f x = y :=
    fun x y h => (law x _ (known x) _ _ h).1.mp rfl
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · exact fun x _ y _ => (law _ _ (known x) _ _ (known y)).1.mpr
  · exact fun x _ y _ => (law _ _ (known x) _ _ (known y)).2.symm
  · intro y
    obtain ⟨x,h⟩ := hits y
    exact ⟨x,unique _ _ h⟩
  · intro x y h
    exact unique _ _ ⟨0,by simpa only [chain] using h⟩

theorem model_homogeneous (b : Schedule) : Homogeneous (model b) :=
  rich_homogeneous (model_rich b)

end
end Logic.Frame
