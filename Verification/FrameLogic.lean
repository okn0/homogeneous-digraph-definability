import FramePad

/-!
Syntax and semantics for prenex existential formulas. A variable occurs
either in the free tuple or in the witness tuple. The constructor 'block'
is a finite conjunction indexed by a fixed initial segment, not a domain
quantifier. Primitive-positive formulas use only equality, the two positive
relations, and these finite conjunctions.
-/
namespace Logic.Frame

abbrev Var (n m : Nat) := Sum (Fin n) (Fin m)

def value {n m : Nat} (v w : Row) : Var n m → Nat
  | .inl i => v i.val
  | .inr j => w j.val

inductive Matrix (n m : Nat) where
  | eq : Var n m → Var n m → Matrix n m
  | line : Var n m → Var n m → Matrix n m
  | pair : Var n m → Var n m → Matrix n m
  | truth
  | neg : Matrix n m → Matrix n m
  | conj : Matrix n m → Matrix n m → Matrix n m
  | disj : Matrix n m → Matrix n m → Matrix n m
  | block : (r : Nat) → (Fin r → Matrix n m) → Matrix n m

variable {n m i j : Nat} {v w f : Row} {E F : Graph} {b : Schedule}

def Holds (E : Graph) (v w : Row) : Matrix n m → Prop
  | .eq a b   => value v w a = value v w b
  | .line a b => Single E (value v w a) (value v w b)
  | .pair a b => Both E (value v w a) (value v w b)
  | .truth => True
  | .neg p => ¬Holds E v w p
  | .conj p q => Holds E v w p ∧ Holds E v w q
  | .disj p q => Holds E v w p ∨ Holds E v w q
  | .block _ parts => ∀ i, Holds E v w (parts i)

def PP : Matrix n m → Prop
  | .neg _ | .disj _ _ => False
  | .conj p q => PP p ∧ PP q
  | .block _ parts => ∀ i, PP (parts i)
  | _ => True

def Target (E : Graph) (n : Nat) (v : Row) := Shape E n v ∧ ¬Active E n v

def Defines (E : Graph) (p : Matrix n m) : Prop :=
  ∀ v, Target E n v ↔ ∃ w, Holds E v w p

theorem all_fin {r : Nat} {P : Nat → Prop} :
    (∀ i : Fin r, P i.val) ↔ ∀ i, i < r → P i :=
  ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i.val i.isLt⟩

instance nearDec (n i j) : Decidable (Near n i j) := by
  unfold Near
  infer_instance

def ringTest (i j : Fin n) : Matrix n m :=
  if i.val = j.val then .truth else
  if Near n i.val j.val then .line (.inl i) (.inl j) else .pair (.inl i) (.inl j)

def newTest (i j : Fin m) : Matrix n m :=
  if i.val = j.val then .truth else .pair (.inr i) (.inr j)

def certificate (n m : Nat) : Matrix n m :=
  .conj (.block n fun i => .block n fun j => ringTest i j)
    (.conj (.block n fun i => .block m fun j => .pair (.inl i) (.inr j))
      (.block m fun i => .block m fun j => newTest i j))

theorem certificate_pp (n m : Nat) : PP (certificate n m) := by
  simp only [certificate,PP]
  refine ⟨?_,fun _ _ => trivial,?_⟩
  · intro i j
    unfold ringTest
    split
    · trivial
    · split <;> trivial
  · intro i j
    unfold newTest
    split <;> trivial

theorem ring_meaning (i j : Fin n) :
    Holds E v w (ringTest (m := m) i j) ↔
    (i.val ≠ j.val → (Near n i.val j.val → Single E (v i.val) (v j.val)) ∧
      (¬ Near n i.val j.val → Both E (v i.val) (v j.val))) := by
  by_cases e : i.val = j.val
  · simp [ringTest, e, Holds]
  · by_cases a : Near n i.val j.val <;> simp [ringTest, e, a, Holds, value]

theorem new_meaning (i j : Fin m) :
    Holds E v w (newTest (n := n) i j) ↔ (i.val ≠ j.val → Both E (w i.val) (w j.val)) := by
  by_cases e : i.val = j.val <;> simp [newTest,e,Holds,value]

theorem certificate_meaning (hn : 4 ≤ n) :
    Holds E v w (certificate n m) ↔ Shape E n v ∧ Extra E n v m w := by
  simp only [certificate,Holds,ring_meaning,new_meaning,value,Shape,Extra,hn,true_and]
  constructor
  · rintro ⟨a,c,d⟩
    exact ⟨fun i hi j hj => a ⟨i,hi⟩ ⟨j,hj⟩,
      fun i hi j hj => c ⟨i,hi⟩ ⟨j,hj⟩,
      fun i hi j hj => d ⟨i,hi⟩ ⟨j,hj⟩⟩
  · rintro ⟨a,c,d⟩
    exact ⟨fun i j => a _ i.isLt _ j.isLt,
      fun i j => c _ i.isLt _ j.isLt, fun i j => d _ i.isLt _ j.isLt⟩

theorem upper (rich : Rich b E) (hn : 4 ≤ n) (t : b n m) :
    PP (certificate n m) ∧ Defines E (certificate n m) := by
  refine ⟨certificate_pp n m, ?_⟩
  intro v
  constructor
  · rintro ⟨s,miss⟩
    obtain ⟨w,h⟩ := (shape_witness rich t s).mp miss
    exact ⟨w,(certificate_meaning hn).mpr ⟨s,h⟩⟩
  · rintro ⟨w,h⟩
    have a := (certificate_meaning hn).mp h
    exact ⟨a.1,(shape_witness rich t a.1).mpr ⟨w,a.2⟩⟩

def scope (n m : Nat) (v w : Row) : Nodes := fun x => Hit n v x ∨ Hit m w x

theorem val_map (f v w : Row) (a : Var n m) :
    value (f ∘ v) (f ∘ w) a = f (value v w a) := by cases a <;> rfl

theorem val_inside (a : Var n m) : scope n m v w (value v w a) := by
  cases a with
  | inl i => exact .inl (atIndex v i.isLt)
  | inr j => exact .inr (atIndex w j.isLt)

theorem keep_matrix (s : Shape E n v) (h : Free E)
    (e : Embeds (Paint E n v) E (scope n m v w) f) (p : Matrix n m) :
    Holds E (f ∘ v) (f ∘ w) p ↔ Holds E v w p := by
  induction p with
  | eq a c =>
    simp only [Holds,val_map]
    exact ⟨e.1 _ (val_inside a) _ (val_inside c), congrArg f⟩
  | line a c =>
    simp only [Holds,val_map]
    exact (e.single (val_inside a) (val_inside c)).trans (paint_single s h)
  | pair a c =>
    simp only [Holds,val_map]
    exact (e.both (val_inside a) (val_inside c)).trans (paint_both s h)
  | truth => rfl
  | neg p ih => exact not_congr ih
  | conj p q ih ij => exact and_congr ih ij
  | disj p q ih ij => exact or_congr ih ij
  | block r g ih => exact forall_congr' ih

/-- Even arbitrary Boolean matrices over equality and the two source
relations cannot succeed below a scheduled witness count. -/
theorem lower (rich : Rich b E) (hn : 4 ≤ n) (short : ∀ k, b n k → m < k)
    (p : Matrix n m) : ¬Defines E p := by
  intro works
  obtain ⟨v,s,miss⟩ := has_frame rich hn
  obtain ⟨w,truth⟩ := (works v).mp ⟨s,miss⟩
  obtain ⟨f,e,_⟩ := rich.extend (Paint E n v) (scope n m v w) (fun _ => False)
    (paint_free rich.free) (bounded_union (hit_bdd n v) (hit_bdd m w))
    (paint_legal s rich.free short) (fun _ h => False.elim h)
    (fun _ h => False.elim h)
  have same := (keep_matrix s rich.free e p).mpr truth
  have target := (works _).mpr ⟨f ∘ w,same⟩
  exact target.2 (e.active (fun _ x => .inl x) (paint_active s rich.free))

theorem bounded_iff (rich : Rich b E) (hn : 4 ≤ n) (m : Nat) :
    ((∃ r, r ≤ m ∧ ∃ p : Matrix n r, Defines E p) ↔ ∃ r, r ≤ m ∧ b n r) ∧
    ((∃ r, r ≤ m ∧ ∃ p : Matrix n r, PP p ∧ Defines E p) ↔ ∃ r, r ≤ m ∧ b n r) := by
  have necessity : ∀ r, r ≤ m → ∀ p : Matrix n r, Defines E p → ∃ r, r ≤ m ∧ b n r := by
    intro r hr p d
    apply Classical.byContradiction
    intro none
    apply lower rich hn _ p d
    intro k hk
    have gt : ¬ k ≤ m := fun le => none ⟨k,le,hk⟩
    omega
  constructor
  · constructor
    · rintro ⟨r,h,p,d⟩
      exact necessity r h p d
    · rintro ⟨r,h,br⟩
      exact ⟨r,h,certificate n r,(upper rich hn br).2⟩
  · constructor
    · rintro ⟨r,h,p,_,d⟩
      exact necessity r h p d
    · rintro ⟨r,h,br⟩
      exact ⟨r,h,certificate n r,upper rich hn br⟩

end Logic.Frame
