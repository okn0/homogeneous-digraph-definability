import FrameBase

/-! Comparing two induced cycles, including different cyclic enumerations. -/
namespace Logic.Frame

variable {E F : Graph} {U : Nodes} {n m k i j x y : Nat} {v w f : Row}

theorem Shape.two (s : Shape E n v) (h : Free E) (hx : Hit n v x) :
    ∃ y z, Hit n v y ∧ Hit n v z ∧ Single E x y ∧ Single E x z ∧ y ≠ z := by
  obtain ⟨a, ha, rfl⟩ := hx
  have hn := next_lt ha
  have hp := prev_lt ha
  exact ⟨_, _, atIndex v hn, atIndex v hp, s.single ha hn (near_next ha),
    s.single ha hp (near_prev ha), fun e => nb_different s.1 ha (s.inj h hn hp e)⟩

theorem Shape.index (s : Shape E n v) (hi : i < n) (hx : Hit n v x)
    (one : Single E (v i) x) : x = v (next n i) ∨ x = v (prev n i) := by
  obtain ⟨a, ha, rfl⟩ := hx
  rcases near_split hi ha (s.near hi ha one) with eq | eq
  · exact .inl (congrArg v eq)
  · exact .inr (congrArg v eq)

theorem run_around (P : Nat → Prop) (hn : 4 ≤ n)
    (step : ∀ i, i < n → P i → P (next n i)) (base : ∃ i, i < n ∧ P i) :
    ∀ i, i < n → P i := by
  obtain ⟨a, ha, pa⟩ := base
  have go : ∀ j, j+1 < n → P j → P (j+1) := by
    intro j hj p
    have q := step j (by omega) p
    simpa [next, show j+1 ≠ n by omega] using q
  have tail : ∀ j, a ≤ j → j < n → P j := by
    intro j
    induction j with
    | zero =>
      intro h _
      have e : a = 0 := by omega
      exact e ▸ pa
    | succ j ih =>
      intro h hj
      by_cases e : a = j+1
      · exact e ▸ pa
      · exact go j hj (ih (by omega) (by omega))
  have z := step (n-1) (by omega) (tail _ (by omega) (by omega))
  have pz : P 0 := by simpa [next, show n-1+1 = n by omega] using z
  intro i
  induction i with
  | zero => exact fun _ => pz
  | succ j ih =>
    intro h
    exact go j h (ih (by omega))

/-- In a single chordless ring an induced ring cannot use a proper subset. -/
theorem all_points (outer : Shape E n v) (inner : Shape F k w) (loop : Free F)
    (sub : InScope (Hit n v) k w)
    (vis : ∀ x, Hit k w x → ∀ y, Hit k w y → Single F x y → Single E x y) :
    InScope (Hit k w) n v := by
  have advance : ∀ i, i < n → Hit k w (v i) → Hit k w (v (next n i)) := by
    intro a ha h
    obtain ⟨y,z,hy,hz,sy,sz,ne⟩ := inner.two loop h
    rcases outer.index ha (sub y hy) (vis _ h _ hy sy) with ey|ey
    · exact ey ▸ hy
    · rcases outer.index ha (sub z hz) (vis _ h _ hz sz) with ez|ez
      · exact ez ▸ hz
      · exact False.elim (ne (ey.trans ez.symm))
  have hn := inner.1
  have hzero := atIndex w (show 0 < k by omega)
  obtain ⟨a, ha, he⟩ := sub _ hzero
  have hbase : Hit k w (v a) := he.symm ▸ hzero
  rintro x ⟨i,hi,rfl⟩
  exact run_around (fun j => Hit k w (v j)) outer.1 advance ⟨a, ha, hbase⟩ i hi

theorem same_size (outer : Shape E n v) (inner : Shape F k w) (le : Free E)
    (lf : Free F) (sub : InScope (Hit n v) k w)
    (vis : ∀ x, Hit k w x → ∀ y, Hit k w y → Single F x y → Single E x y) :
    k = n := by
  have rev := all_points outer inner lf sub vis
  exact Nat.le_antisymm (hit_le (fun _ _ => inner.inj lf) sub)
    (hit_le (fun _ _ => outer.inj le) rev)

theorem Active.top (a : Active E n v) (hn : 4 ≤ n)
    (rank : Row) (inc : ∀ x y, One E x y → rank x ≠ 0 → rank x < rank y) :
    ∀ x, Hit n v x → rank x = 0 := by
  obtain ⟨m, ⟨i,hi,ei⟩, big⟩ := maximum (by omega : 0 < n) (fun i => rank (v i))
  have zero : rank (v i) = 0 := by
    apply Classical.byContradiction
    intro pos
    obtain ⟨y,⟨j,hj,rfl⟩,one⟩ := a _ (atIndex v hi)
    have bad := inc _ _ one pos
    have le := big _ (atIndex _ hj)
    change rank (v i) = m at ei
    change rank (v j) ≤ m at le
    omega
  rintro x ⟨j,hj,rfl⟩
  have le := big _ (atIndex _ hj)
  change rank (v i) = m at ei
  change rank (v j) ≤ m at le
  omega

theorem Active.transport (a : Active E n v) (back : InScope (Hit n v) k w)
    (forth : InScope (Hit k w) n v)
    (same : ∀ x, Hit n v x → ∀ y, Hit n v y → (E x y ↔ F x y)) :
    Active F k w := by
  intro x hx
  have hx' := back _ hx
  obtain ⟨y, hy, yes, no⟩ := a _ hx'
  exact ⟨y,forth _ hy,(same x hx' y hy).mp yes,
    fun e => no ((same y hy x hx').mpr e)⟩

theorem Embeds.one (e : Embeds F E U f) (hx : U x) (hy : U y) :
    One E (f x) (f y) ↔ One F x y := by
  simp only [One, e.2 _ hx _ hy, e.2 _ hy _ hx]

theorem Embeds.both (e : Embeds F E U f) (hx : U x) (hy : U y) :
    Both E (f x) (f y) ↔ Both F x y := by
  simp only [Both, e.2 _ hx _ hy, e.2 _ hy _ hx]

theorem Embeds.single (e : Embeds F E U f) (hx : U x) (hy : U y) :
    Single E (f x) (f y) ↔ Single F x y := by
  simp only [Single, e.one hx hy, e.one hy hx]

theorem Embeds.shape (e : Embeds F E U f) (h : InScope U n v) (s : Shape F n v) :
    Shape E n (f ∘ v) := by
  refine ⟨s.1, ?_⟩
  intro i hi j hj ne
  have l := h _ (atIndex v hi)
  have r := h _ (atIndex v hj)
  exact ⟨fun a => (e.single l r).mpr ((s.2 i hi j hj ne).1 a),
    fun a => (e.both l r).mpr ((s.2 i hi j hj ne).2 a)⟩

theorem Embeds.active (e : Embeds F E U f) (h : InScope U n v) (a : Active F n v) :
    Active E n (f ∘ v) := by
  rintro x ⟨i,hi,rfl⟩
  obtain ⟨y,hy,one⟩ := a _ (atIndex v hi)
  obtain ⟨j,hj,rfl⟩ := hy
  exact ⟨_,atIndex (f ∘ v) hj, (e.one (h _ (atIndex v hi)) (h _ (atIndex v hj))).mpr one⟩

theorem bounded_union {V : Nodes} (a : Bounded U) (b : Bounded V) :
    Bounded (fun x => U x ∨ V x) := by
  obtain ⟨t, ht⟩ := a
  obtain ⟨u, hu⟩ := b
  refine ⟨t+u, ?_⟩
  intro x h
  rcases h with left | right
  · have := ht x left
    omega
  · have := hu x right
    omega

end Logic.Frame
