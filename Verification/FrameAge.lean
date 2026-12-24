import FrameWords

/-!
A finite Boolean age algorithm, correct even for input predicates
that have loops or arbitrary behaviour outside the given labels.
-/
namespace Logic.Frame

def forbidden (b e : Bits) (l : Nat) : Bool :=
  (List.range (l+1)).any fun n => (List.range (l+1)).any fun m =>
    b n m && decide (4 ≤ n) &&
    (words l n).any fun v => testShape e n v && testActive e n v &&
      (words l m).any fun w => testExtra e n v m w

def valid (b e : Bits) (l : Nat) : Bool :=
  ((List.range l).all fun i => !(e i i)) && !(forbidden b e l)

def onLabels (e : Bits) (l : Nat) : Graph :=
  fun x y => x < l ∧ y < l ∧ holdsB e x y

variable {b e : Bits} {l : Nat}

theorem labels_agree (e : Bits) (l : Nat) : Agree (onLabels e l) (holdsB e) (Init l) :=
  fun _ hx _ hy => ⟨fun t => t.2.2,fun t => ⟨hx,hy,t⟩⟩

theorem forbidden_iff (loop : Free (onLabels e l)) :
    forbidden b e l = true ↔ ¬ Legal (holdsB b) (onLabels e l) (Init l) := by
  simp only [forbidden, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_iff,check_shape,check_active,check_extra]
  constructor
  · rintro ⟨n,_,m,_,⟨t,_⟩,v,hv,⟨s,a⟩,w,hw,exp⟩ ok
    have h : Agree (holdsB e) (onLabels e l) (Init l) :=
      fun x hx y hy => (labels_agree e l x hx y hy).symm
    exact agree_legal ok h (fun _ u => u) n m v w t (word_scope hv) (word_scope hw) s a exp
  · intro bad
    apply Classical.byContradiction
    intro miss
    apply bad
    intro n m v w t hv hw s a ext
    have hn : n ≤ l := hit_le (m := l) (w := id) (v := v)
      (fun _ _ => s.inj loop) (fun x hx => ⟨x,hv x hx,rfl⟩)
    have hm : m ≤ l := hit_le (m := l) (w := id) (v := w)
      (fun _ _ => ext.inj loop) (fun x hx => ⟨x,hw x hx,rfl⟩)
    have j : Embeds (onLabels e l) (holdsB e) (Init l) id :=
      ⟨fun _ _ _ _ eq => eq,fun x hx y hy => (labels_agree e l x hx y hy).symm⟩
    obtain ⟨p,hp,cp⟩ := word_find hv
    obtain ⟨q,hq,cq⟩ := word_find hw
    exact miss ⟨n,Nat.lt_succ_of_le hn,m,Nat.lt_succ_of_le hm,⟨t,s.1⟩,
      p,hp,⟨cp.shape (j.shape hv s),cp.active (j.active hv a)⟩,
      q,hq,cp.extra cq (j.extra hv hw ext)⟩

theorem age_correct (b e : Bits) (l : Nat) :
    valid b e l = true ↔ ∃ f, Embeds (holdsB e) (model (holdsB b)) (Init l) f := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · rintro ⟨loop,neg⟩
    have free : Free (onLabels e l) := fun x h => loop x h.1 h.2.2
    have ok := Classical.byContradiction (fun bad => neg ((forbidden_iff free).mpr bad))
    obtain ⟨f,j,_⟩ := (model_rich (holdsB b)).extend (onLabels e l) (Init l)
      (fun _ => False) free ⟨l,fun _ h => h⟩ ok (by simp) (by simp)
    exact ⟨f,j.1,fun x hx y hy => (j.2 x hx y hy).trans (labels_agree e l x hx y hy)⟩
  · rintro ⟨f,j⟩
    have loop : ∀ x, x < l → ¬ (e x x = true) :=
      fun x h a => model_free _ _ ((j.2 x h x h).mpr a)
    have free : Free (onLabels e l) := fun x h => loop x h.1 h.2.2
    have ok := restrict_legal (model_legal _) j (fun _ _ => trivial)
    exact ⟨loop, fun bad => (forbidden_iff free).mp bad
      (agree_legal ok (labels_agree e l) (fun _ u => u))⟩

end Logic.Frame
