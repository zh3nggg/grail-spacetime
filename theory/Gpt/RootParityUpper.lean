import Gpt.RootMarkSpan
import Gpt.RootParityLocal

/-!
Sharper witness bound for even rounded spans. Away from the minimum
observed length, an active linear constraint pins both endpoint slopes.
Only a saturated gap of exactly one minimum length can link two slopes
without prescribing either. Each connected pair has an increasing chain,
possibly of length zero when the two positions coincide. A shortest
conflict has no pinned interior position.
-/

noncomputable section
namespace Gravity.Windows.Widths
open Set Parity
open scoped Classical

variable {ι : Type*} {W : Widths} {R α c d : ℝ} {X Y : ι → ℝ} {i j : ι}
    {k : ℕ} {a : ℕ → ι}

namespace ParityUpper

/-- An increasing chain of saturated gaps. Only its first k+1 terms matter. -/
def Path (W : Widths) (X Y : ι → ℝ) (k : ℕ) (a : ℕ → ι) : Prop :=
  ∀ t : ℕ, t < k → Parity.Step W (X (a (t+1))-X (a t)) (Y (a (t+1))-Y (a t))

theorem Path.gap (p : Path W X Y k a) :
    X (a k)-X (a 0) = (k:ℝ)*W.L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun t ht => p t (by omega))
    rw [Nat.cast_succ]
    linarith [(p k (by omega)).1]

theorem Path.append (p : Path W X Y k a)
    (h : Parity.Step W (X j-X (a k)) (Y j-Y (a k))) :
    ∃ b, Path W X Y (k+1) b ∧ b 0 = a 0 ∧ b (k+1) = j := by
  let b := fun t => if t = k+1 then j else a t
  refine ⟨b,?_,by simp [b],by simp [b]⟩
  intro t ht
  rcases Nat.lt_succ_iff.mp ht |>.eq_or_lt with he|he
  · subst t
    simpa [b] using h
  · simpa only [b,ite_eq_right (by omega : t+1 ≠ k+1),ite_eq_right (ne_of_lt ht)] using p t he

theorem Path.prepend (p : Path W X Y k a)
    (h : Parity.Step W (X (a 0)-X i) (Y (a 0)-Y i)) :
    ∃ b, Path W X Y (k+1) b ∧ b 0 = i ∧ b (k+1) = a k := by
  let b : ℕ → ι := fun t => if t = 0 then i else a (t-1)
  refine ⟨b,?_,by simp [b],by simp [b]⟩
  rintro (_|t) ht
  · simpa [b] using h
  · simpa [b] using p t (by omega)

/-- Endpoints are specified by position, allowing repeated indices. -/
def Rise (W : Widths) (X Y : ι → ℝ) (i j : ι) : Prop :=
  ∃ k a, Path W X Y k a ∧ X (a 0) = X i ∧ X (a k) = X j

def Joined (W : Widths) (X Y : ι → ℝ) (i j : ι) : Prop :=
  Rise W X Y i j ∨ Rise W X Y j i

theorem zero_rise (W : Widths) (Y : ι → ℝ) (h : X i = X j) : Rise W X Y i j :=
  ⟨0,fun _ => i,fun _ ht => (Nat.not_lt_zero _ ht).elim,rfl,h⟩

theorem Rise.right (same : ∀ i j, X i = X j → Y i = Y j)
    (h : Parity.Step W (X j-X i) (Y j-Y i)) {u : ι} (p : Rise W X Y u i) :
    Rise W X Y u j := by
  obtain ⟨n,b,q,e,f⟩ := p
  obtain ⟨b',q',g,h'⟩ := q.append (j:=j) (by rw [same _ _ f,f]; exact h)
  exact ⟨n+1,b',q',by rw [g,e],by rw [h']⟩

theorem Rise.left (same : ∀ i j, X i = X j → Y i = Y j)
    (h : Parity.Step W (X j-X i) (Y j-Y i)) {u : ι} (p : Rise W X Y j u) :
    Rise W X Y i u := by
  obtain ⟨n,b,q,e,f⟩ := p
  obtain ⟨b',q',g,h'⟩ := q.prepend (i:=i) (by rw [same _ _ e,e]; exact h)
  exact ⟨n+1,b',q',by rw [g],by rw [h',f]⟩

/-- Extend an increasing chain at the advancing end, or drop one
step at the retreating end. This avoids any simplicity assumption. -/
theorem slide (same : ∀ i j, X i = X j → Y i = Y j)
    (h : Parity.Step W (X j-X i) (Y j-Y i)) (u : ι) :
    Joined W X Y u i ↔ Joined W X Y u j := by
  constructor
  · rintro (p|⟨k,b,q,e,f⟩)
    · exact Or.inl (p.right same h)
    cases k with
    | zero => exact Or.inl ((zero_rise W Y (f.symm.trans e)).right same h)
    | succ k =>
      have he : X (b 1) = X j := by linarith [h.1,(q 0 (by omega)).1]
      exact Or.inr ⟨k,fun t => b (t+1),fun t ht => q (t+1) (by omega),he,f⟩
  · rintro (⟨k,b,q,e,f⟩|p)
    · cases k with
      | zero => exact Or.inr ((zero_rise W Y (f.symm.trans e)).left same h)
      | succ k =>
        have he : X (b k) = X i := by linarith [h.1,(q k (by omega)).1]
        exact Or.inl ⟨k,b,fun t ht => q t (by omega),e,he⟩
    exact Or.inr (p.left same h)

/-- The extra indices l and r supply opposite pins to a connected pair. -/
def Conflict (W : Widths) (X Y : ι → ℝ) (k : ℕ) : Prop :=
  ∃ (a : ℕ → ι) (l r : ι) (c d : ℝ), Path W X Y k a ∧
    Parity.Pin W X Y (a 0) l c ∧ Parity.Pin W X Y (a k) r d ∧ c ≠ d

def Low (W : Widths) (X Y : ι → ℝ) (i : ι) : Prop :=
  ∃ u v, Parity.Pin W X Y u v (1-W.e) ∧ Joined W X Y u i

def slope (W : Widths) (X Y : ι → ℝ) (i : ι) : ℝ :=
  if Low W X Y i then 1-W.e else 1+W.e

theorem same_slope (W : Widths) (Y : ι → ℝ) (h : X i = X j) :
    slope W X Y i = slope W X Y j := by
  have he : Low W X Y i ↔ Low W X Y j := by simp only [Low,Joined,Rise,h]
  simp only [slope,he]

theorem step_slope (same : ∀ i j, X i = X j → Y i = Y j)
    (h : Parity.Step W (X j-X i) (Y j-Y i)) : slope W X Y j = slope W X Y i := by
  have he : Low W X Y i ↔ Low W X Y j := by
    unfold Low
    simp only [slide same h]
  simp only [slope,he]

theorem swap_pin (p : Parity.Pin W X Y i j c) : Parity.Pin W X Y j i c := p.symm

theorem move_pin (same : ∀ i j, X i = X j → Y i = Y j)
    (p : Parity.Pin W X Y i j c) {u : ι} (h : X u = X i) : Parity.Pin W X Y u j c := by
  unfold Pin
  rw [same _ _ h,h]
  exact p

theorem fixed_slope (same : ∀ i j, X i = X j → Y i = Y j)
    (free : ∀ k, ¬ Conflict W X Y k) (p : Parity.Pin W X Y i j c) :
    slope W X Y i = c := by
  unfold slope
  split
  · rename_i h
    obtain ⟨u,v,pv,⟨k,b,q,e,f⟩|⟨k,b,q,e,f⟩⟩ := h
    · by_contra ne
      exact free k ⟨b,v,j,_,_,q,move_pin same pv e,move_pin same p f,ne⟩
    · by_contra ne
      exact free k ⟨b,j,v,_,_,q,move_pin same p e,move_pin same pv f,Ne.symm ne⟩
  · rename_i h
    have hc : Parity.Rate W c := p.elim (fun q => q.2.1) (fun q => q.2.1)
    rcases hc with rfl|rfl
    · exact (h ⟨i,j,p,Or.inl (zero_rise W Y rfl)⟩).elim
    · rfl

theorem pinned_slopes (same : ∀ i j, X i = X j → Y i = Y j)
    (free : ∀ k, ¬ Conflict W X Y k) (p : Parity.Hit W (X j-X i) (Y j-Y i) c) :
    slope W X Y j = c ∧ slope W X Y i = c :=
  ⟨fixed_slope same free (Or.inr p),fixed_slope same free (Or.inl p)⟩

theorem long_slopes (same : ∀ i j, X i = X j → Y i = Y j)
    (free : ∀ k, ¬ Conflict W X Y k) (lt : X i < X j)
    (hc : Parity.Rate W c) (hl : W.L ≤ X j-X i) (eq : Y j-Y i = c*(X j-X i)) :
    slope W X Y j = slope W X Y i ∧ (W.L < X j-X i → slope W X Y j = c) := by
  rcases hl.eq_or_lt with h|h
  · have step : Parity.Step W (X j-X i) (Y j-Y i) := by
      refine ⟨h.symm,?_⟩
      rcases hc with rfl|rfl
      · exact Or.inl eq
      · exact Or.inr eq
    exact ⟨step_slope same step,fun hh => (hh.ne h).elim⟩
  have ht : Parity.Hit W (X j-X i) (Y j-Y i) c :=
    ⟨sub_pos.mpr lt,hc,Or.inr ⟨h,eq⟩⟩
  obtain ⟨hj,hi⟩ := pinned_slopes same free ht
  exact ⟨hj.trans hi.symm,fun _ => hj⟩

/-- If all scalar pair tests pass, only a saturated chain with
opposite endpoint pins can prevent a simultaneous solution. -/
theorem consistent (hu : W.e < 1)
    (same : ∀ i j, X i = X j → Y i = Y j)
    (pairs : ∀ i j, X i < X j → ∃ u v, W.Contacts (X j-X i) (Y j-Y i) u v)
    (free : ∀ k, ¬ Conflict W X Y k) :
    W.Tangent X Y (slope W X Y) := by
  refine ⟨?_,fun i j e => ⟨same i j e,same_slope W Y e⟩,?_⟩
  · intro i
    unfold Slopes slope
    split
    · exact ⟨by linarith,le_rfl,by linarith [W.lo]⟩
    · exact ⟨by linarith [W.lo],by linarith [W.lo],le_rfl⟩
  intro j i lt
  obtain ⟨_,_,p⟩ := pairs i j lt
  refine ⟨p.pos,p.short,?_,?_,p.long,?_,?_⟩
  · intro ht he
    exact pinned_slopes same free
      ⟨sub_pos.mpr lt,Or.inl rfl,Or.inl ⟨ht,by rw [he]; ring⟩⟩
  · intro ht he
    exact pinned_slopes same free
      ⟨sub_pos.mpr lt,Or.inr rfl,Or.inl ⟨ht,by rw [he]; ring⟩⟩
  · exact long_slopes same free lt (Or.inl rfl)
  · exact long_slopes same free lt (Or.inr rfl)

/-- The noncritical active faces really do fix each endpoint value. -/
theorem hit_value {t z u v : ℝ} (p : W.Contacts t z u v)
    (h : Parity.Hit W t z c) : u = c ∧ v = c := by
  obtain ⟨_,hc,⟨hs,hz⟩|⟨hl,hz⟩⟩ := h
  · rcases hc with rfl|rfl
    · exact p.shortLo hs (by rw [hz]; ring)
    · exact p.shortHi hs (by rw [hz]; ring)
  · rcases hc with rfl|rfl
    · obtain ⟨e,g⟩ := p.bottom hl.le hz
      exact ⟨g hl,e.symm.trans (g hl)⟩
    · obtain ⟨e,g⟩ := p.top hl.le hz
      exact ⟨g hl,e.symm.trans (g hl)⟩

/-- Pair tests inherited from an actual subtable. Slopes outside
the indicated finite set carry no requirements. -/
structure Table (W : Widths) (X Y : ι → ℝ) (s : Finset ι) (V : ι → ℝ) : Prop where
  same : ∀ i ∈ s, ∀ j ∈ s, X i = X j → Y i = Y j
  pair : ∀ i ∈ s, ∀ j ∈ s, X i < X j → W.Contacts (X j-X i) (Y j-Y i) (V j) (V i)

variable {s : Finset ι} {V : ι → ℝ}

theorem table_of_records (ha : 0 < α) (hR : 3*W.L ≤ 2*R)
    (hx : ∀ i, X i ∈ Ioo (-R) R)
    (p : W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i)) :
    ∃ V, Table W X Y s V := by
  obtain ⟨b,hb⟩ := Records.paint (W:=W) p ha hR (fun i => hx i)
  let v := fun i => if h : i ∈ s then W.paint b ⟨i,h⟩ else 0
  refine ⟨v,fun i hi j hj e => (hb.same ⟨i,hi⟩ ⟨j,hj⟩ e).1,?_⟩
  intro i hi j hj lt
  simpa only [v,dite_eq_left hi,dite_eq_left hj] using hb.contact ⟨j,hj⟩ ⟨i,hi⟩ lt

theorem Table.fixed (p : Table W X Y s V) (hi : i ∈ s) (hj : j ∈ s)
    (h : Parity.Pin W X Y i j c) : V i = c := by
  rcases h with h|h
  · exact (hit_value (p.pair i hi j hj (sub_pos.mp h.1)) h).2
  · exact (hit_value (p.pair j hj i hi (sub_pos.mp h.1)) h).1

theorem Table.link (p : Table W X Y s V) (hi : i ∈ s) (hj : j ∈ s)
    (h : Parity.Step W (X j-X i) (Y j-Y i)) : V j = V i := by
  have b := p.pair i hi j hj (by linarith [W.pos,h.1])
  rcases h.2 with he|he
  · exact (b.bottom h.1.ge he).1
  · exact (b.top h.1.ge he).1

theorem Table.constant (p : Table W X Y s V) (q : Path W X Y k a)
    (hs : ∀ t ≤ k, a t ∈ s) : V (a k) = V (a 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (p.link (hs k (by omega)) (hs (k+1) le_rfl) (q k (by omega))).trans
      (ih (fun t ht => q t (by omega)) (fun t ht => hs t (by omega)))

/-- Keep the k+1 chain positions and the two witnesses of the pins.
No distinctness is needed. -/
theorem small_conflict (p : Conflict W X Y k)
    (ha : 0 < α) (hR : 3*W.L ≤ 2*R) (hx : ∀ i, X i ∈ Ioo (-R) R) :
    ∃ s : Finset ι, s.Nonempty ∧ s.card ≤ k+3 ∧
      ¬ W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i) := by
  obtain ⟨a,l,r,c,d,q,hl,hr,opp⟩ := p
  let m := (Finset.range (k+1)).image a
  let s := insert l (insert r m)
  have hc : s.card ≤ k+3 := by
    have hm : m.card ≤ k+1 := Finset.card_image_le.trans (Finset.card_range _).le
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hm 1)) 1)
  have hit (t : ℕ) (ht : t ≤ k) : a t ∈ s :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem a (Finset.mem_range.mpr (by omega))))
  refine ⟨s,⟨_,hit 0 (by omega)⟩,hc,?_⟩
  intro h
  obtain ⟨V,hV⟩ := table_of_records ha hR hx h
  have el := hV.fixed (hit 0 (by omega)) (Finset.mem_insert_self _ _) hl
  have er := hV.fixed (hit k le_rfl)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hr
  exact opp (el.symm.trans ((hV.constant q hit).symm.trans er))

/-- A new pin at any interior index gives a shorter conflict with
one of the two ends. This includes a witness reused by both edges. -/
theorem interior {l r : ι} (q : Path W X Y k a)
    (hl : Parity.Pin W X Y (a 0) l c) (hr : Parity.Pin W X Y (a k) r d)
    (opp : c ≠ d) (minimal : ∀ t < k, ¬ Conflict W X Y t) :
    ∀ t : ℕ, 0 < t → t < k → ∀ i b, ¬ Parity.Pin W X Y (a t) i b := by
  intro t ht hk i b h
  by_cases e : c = b
  · let f := fun u => a (t+u)
    have hf : Path W X Y (k-t) f := by
      intro u hu
      simpa only [f,← Nat.add_assoc] using q (t+u) (by omega)
    have ef : f (k-t) = a k := by simp only [f,Nat.add_sub_of_le hk.le]
    exact minimal (k-t) (by omega) ⟨f,i,r,b,d,hf,by simpa only [f,Nat.add_zero] using h,
      by rw [ef]; exact hr,fun bad => opp (e.trans bad)⟩
  · exact minimal t hk ⟨a,l,i,c,b,fun u hu => q u (by omega),hl,h,e⟩

/-- The excluded case is a shortest conflict using the entire
even number of available lattice positions. -/
theorem shorter (lo : 0 < W.e) (room : 3 ≤ 2*R/W.L)
    (even : ⌈2*R/W.L⌉₊ % 2 = 0)
    (hx : ∀ i, X i ∈ Ioo (-R) R)
    (pairs : ∀ i j, X i < X j → ∃ u v, W.Contacts (X j-X i) (Y j-Y i) u v)
    (p : Conflict W X Y k) (minimal : ∀ t < k, ¬ Conflict W X Y t) :
    k+3 ≤ ⌈2*R/W.L⌉₊+1 := by
  obtain ⟨a,l,r,c,d,q,hl,hr,opp⟩ := p
  have hk : k < ⌈2*R/W.L⌉₊ := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ W.pos).mpr
    rw [← q.gap]
    linarith [(hx (a 0)).1,(hx (a k)).2]
  have hD : 2 < ⌈2*R/W.L⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
  by_contra hn
  have he : ⌈2*R/W.L⌉₊ = k+1 := by omega
  have span : 2*R ≤ ((k:ℝ)+1)*W.L := by
    have hc := Nat.le_ceil (2*R/W.L)
    rw [he,Nat.cast_succ] at hc
    exact (div_le_iff₀ W.pos).mp hc
  exact odd_impossible lo (by omega) (by omega) span hx pairs q hl hr opp
    (interior q hl hr opp minimal)

/-- Repeated positions are handled by the same two-point tests. -/
theorem numerical (ha : 0 < α) (hR : 3*W.L ≤ 2*R)
    (hx : ∀ i, X i ∈ Ioo (-R) R)
    (hc : 2 ≤ k)
    (p : ∀ s : Finset ι, s.Nonempty → s.card ≤ k →
      W.allLong.Records α R (fun i : ↥s => X i) (fun i : ↥s => Y i)) :
    (∀ i j, X i = X j → Y i = Y j) ∧
    (∀ i j, X i < X j → ∃ u v, W.Contacts (X j-X i) (Y j-Y i) u v) := by
  have sub (i j : ι) : ∃ V, Table W X Y {i,j} V := by
    apply table_of_records ha hR hx
    apply p _ ⟨i,by simp⟩
    exact (Finset.card_insert_le i ({j} : Finset ι)).trans (by simpa using hc)
  constructor
  · intro i j h
    obtain ⟨_,q⟩ := sub i j
    exact q.same i (by simp) j (by simp) h
  · intro i j h
    obtain ⟨V,q⟩ := sub i j
    exact ⟨V j,V i,q.pair i (by simp) j (by simp) h⟩

end ParityUpper

open ParityUpper

/-- An even rounded span reduces the general bound by one. The
conclusion uses exact vacuum observations on a common beam. -/
theorem even_witness_size (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (room : 3 ≤ 2*R/W.L)
    (even : ⌈2*R/W.L⌉₊ % 2 = 0) : W.WitnessSize α R (⌈2*R/W.L⌉₊+1) := by
  have hR := (le_div_iff₀ W.pos).mp room
  have hc : 2 ≤ ⌈2*R/W.L⌉₊+1 := by
    have h : 0 < ⌈2*R/W.L⌉₊ := Nat.lt_ceil.mpr (by simp; linarith)
    omega
  intro n hn X Y hx bad
  let inst : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra! h
  obtain ⟨same,pairs⟩ := numerical ha hR hx hc h
  have ex : ∃ k, Conflict W X Y k := by
    by_contra! free
    exact bad ((exact_iff ha hR hs hx).mpr (consistent hi same pairs free).painted)
  have short := shorter lo room even hx pairs (Nat.find_spec ex)
    (fun _ ht => Nat.find_min ex ht)
  obtain ⟨s,hne,hcard,hbad⟩ := small_conflict (Nat.find_spec ex) ha hR hx
  exact hbad (h s hne (hcard.trans short))

/-- The unified upper bound is the largest odd integer at most
ceil (2R/L) + 2. -/
theorem parity_witness_size (lo : 0 < W.e) (hi : W.e < 1)
    (ha : 0 < α) (hs : (1+W.e)*α*R^2 < 2) (room : 3 ≤ 2*R/W.L) :
    W.WitnessSize α R (2*((⌈2*R/W.L⌉₊-1)/2)+3) := by
  have h : 0 < ⌈2*R/W.L⌉₊ := Nat.lt_ceil.mpr (by simp; linarith)
  by_cases even : ⌈2*R/W.L⌉₊ % 2 = 0
  · rw [show 2*((⌈2*R/W.L⌉₊-1)/2)+3 = ⌈2*R/W.L⌉₊+1 by omega]
    exact even_witness_size lo hi ha hs room even
  rw [show 2*((⌈2*R/W.L⌉₊-1)/2)+3 = ⌈2*R/W.L⌉₊+2 by omega]
  intro n hn X Y hx bad
  let inst : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact obstruction_bound ha ((le_div_iff₀ W.pos).mp room) hs hx bad

#print axioms ParityUpper.consistent
#print axioms ParityUpper.small_conflict
#print axioms ParityUpper.shorter
#print axioms even_witness_size
#print axioms parity_witness_size

end Gravity.Windows.Widths
