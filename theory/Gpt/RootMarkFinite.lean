import Gpt.RootMarkShort
import Gpt.RootMarkLong
import Gpt.RootMarkTheorems

/-!
A finite criterion for all of the boundary, with auxiliary slopes V.
The test records two-point inequalities, strict saturation bounds and
compatibility of the slopes across the active faces.
-/
noncomputable section
namespace Gravity.Windows.Widths
open Set MeasureTheory Filter Topology Marks

variable {ι : Type*} {W : Widths} {v u t z α R : ℝ} {X Y V : ι → ℝ}

structure Contacts (W : Widths) (t z u v : ℝ) : Prop where
  pos : 0 < z
  short : t < W.L → W.Allowed t z
  shortLo : t < W.L → z = (1-W.e)*t-2*W.e*W.L → u = 1-W.e ∧ v = 1-W.e
  shortHi : t < W.L → z = (1+W.e)*t+2*W.e*W.L → u = 1+W.e ∧ v = 1+W.e
  long : W.L ≤ t → (1-W.e)*t ≤ z ∧ z ≤ (1+W.e)*t
  bottom : W.L ≤ t → z = (1-W.e)*t → u = v ∧ (W.L < t → u = 1-W.e)
  top : W.L ≤ t → z = (1+W.e)*t → u = v ∧ (W.L < t → u = 1+W.e)

structure Tangent (W : Widths) (X Y V : ι → ℝ) : Prop where
  range : ∀ i, W.Slopes (V i)
  same : ∀ i j, X i = X j → Y i = Y j ∧ V i = V j
  contact : ∀ i j, X j < X i → W.Contacts (X i-X j) (Y i-Y j) (V i) (V j)

theorem Contacts.stable (p : W.Contacts t z u v) (ht : 0 < t) (hu : W.Slopes u) :
    W.FloatData t z u v := by
  rcases lt_or_ge t W.L with h|h
  · exact float_short ht h (p.short h) (p.shortLo h) (p.shortHi h)
  exact float_long h p.pos hu (p.long h).1 (p.long h).2 (p.bottom h) (p.top h)

theorem Tangent.pair (p : W.Tangent X Y V) (i j : ι) :
    W.FloatData (X i-X j) (Y i-Y j) (V i) (V j) := by
  rcases lt_trichotomy (X j) (X i) with h|h|h
  · exact (p.contact i j h).stable (sub_pos.mpr h) (p.range i)
  · obtain ⟨hy,hv⟩ := p.same j i h
    rw [h,hy,hv,sub_self,sub_self]
    exact FloatData.same (p.range i)
  simpa only [neg_sub] using ((p.contact j i h).stable (sub_pos.mpr h) (p.range j)).flip

variable [Finite ι] [Nonempty ι]

theorem Tangent.realize (p : W.Tangent X Y V) : Realizes W.allLong.tests X Y := by
  have he : ∀ᶠ q in 𝓝 (0:Shift), ∀ i j, W.Safe q.1
      (move (X i-X j) q) (vary (Y i-Y j) (V i) (V j) q) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => p.pair i j
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp he
  let d := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have du : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have de : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  apply (toll_charge W hd du).affine hd (V:=V) (fun i => (p.range i).1.le)
  intro i j s hs t ht
  have hq : (d,s,t) ∈ Metric.ball (0:Shift) ε := by
    simp only [Metric.mem_ball,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,
      Real.dist_eq,sub_zero,max_lt_iff,abs_of_pos hd]
    exact ⟨de,abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩,
      abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have hh : W.Safe d (move (X i-X j) (d,s,t)) (vary (Y i-Y j) (V i) (V j) (d,s,t)) :=
    h hq i j
  rw [show (X i+s)-(X j+t) = move (X i-X j) (d,s,t) by unfold move;ring,
    show (Y i+V i*s)-(Y j+V j*t) = vary (Y i-Y j) (V i) (V j) (d,s,t) by unfold vary;ring]
  exact hh.1

theorem Tangent.records (p : W.Tangent X Y V)
    (ha : 0 < α) (hr : W.L ≤ 2*R) (hs : (1+W.e)*α*R^2 < 2)
    (hx : ∀ i, X i ∈ Icc (-R) R) : W.Records α R X Y :=
  Records.of_smooth ha hr hs hx p.realize

#print axioms Tangent.realize
#print axioms Tangent.records
end Gravity.Windows.Widths
