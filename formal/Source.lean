import Flow
import Mode
import Generator
noncomputable section
open MeasureTheory QuantumPingPong Filter Topology Set
open scoped Laplacian BoundedContinuousFunction
namespace Ping

lemma amp_cont : Continuous amplitude := Complex.continuous_ofReal.comp
  ((continuous_iff_continuousAt.mpr (fun x => (y_deriv x).continuousAt)).comp chart.continuous)

lemma amp_bound (x : X) : ‖amplitude x‖ ≤ 1 := by
  rw [amplitude, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ypos _)]
  exact yone _

def source : H := mult amplitude amp_cont amp_bound a
def background : H := P 0 a - source

lemma source_ae : ∀ᵐ x, source x = amplitude x * a x :=
  mult_ae _ _ _ _

lemma source_norm : ‖source‖ ≤ ‖a‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [source_ae] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (amp_bound x)

lemma background_ae : ∀ᵐ x, background x = (w (chart x) : ℂ) * a x := by
  unfold background
  filter_upwards [Lp.coeFn_sub (P 0 a) source, P_ae 0 a, source_ae] with x hs hp hf
  rw [hs, Pi.sub_apply, hp, hf, V_apply]
  change ((field 0 (chart x) : ℂ) * a x - amplitude x * a x) = _
  simp only [field, q, max_self, mul_zero, Real.exp_zero, one_mul, amplitude,
    Complex.ofReal_add]
  ring

lemma background_laplace :
    Δ (Lp.toTemperedDistribution a) = Lp.toTemperedDistribution background := by
  apply station
  filter_upwards [background_ae, a_ae] with x hx ha
  rw [hx, ha, amplitude, Complex.ofReal_mul]

lemma background_split (t : ℝ) (ht : 0 ≤ t) :
    P t a = background + decay t • source := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add background (decay t • source), Lp.coeFn_smul (decay t) source,
    background_ae, P_ae t a, source_ae] with x hs hc hb hp hf
  rw [hs, Pi.add_apply, hc, Pi.smul_apply, hb, hp, hf, V_apply, Complex.real_smul]
  change (field t (chart x) : ℂ) * a x = _
  simp only [field, q, max_eq_left ht, decay, amplitude, Complex.ofReal_add, Complex.ofReal_mul]
  ring

abbrev PathH := ℝ →ᵇ H
def adjust (v : PathH) (t : ℝ) := decay t • v t
def raw (v : PathH) (t : ℝ) := a + U t (adjust v t)
def force (v : PathH) (r : ℝ) :=
  P r (U r (adjust v r)) + decay r • source
def interaction (v : PathH) (r : ℝ) := Complex.I • U (-r) (force v r)

lemma decay_cont : Continuous decay := by unfold decay; fun_prop
lemma adjust_cont (v : PathH) : Continuous (adjust v) := decay_cont.smul v.continuous
lemma raw_cont (v : PathH) : Continuous (raw v) := by
  have h := U_joint.comp ((adjust_cont v).prodMk continuous_id)
  exact (continuous_const (y := a)).add h
lemma force_cont (v : PathH) : Continuous (force v) :=
  (P_joint.comp ((U_joint.comp ((adjust_cont v).prodMk continuous_id)).prodMk continuous_id)).add
    (decay_cont.smul (continuous_const (y := source)))
lemma U_cont_apply {f : ℝ → H} (hf : Continuous f) :
    Continuous (fun r => U (-r) (f r)) := by
  have h := U_joint.comp (hf.prodMk (show Continuous (fun t : ℝ => -t) by fun_prop))
  exact h

lemma force_cont' (v : PathH) : Continuous (fun r => U (-r) (force v r)) :=
  U_cont_apply (force_cont v)

lemma map_real (L : H →L[ℂ] H) (r : ℝ) (z : H) : L (r • z) = r • L z :=
  map_smul (L.restrictScalars ℝ) r z

lemma interaction_shift (v : PathH) (t s : ℝ) :
    interaction v (t+s) = decay t • kernel source t s (v (t+s)) := by
  unfold interaction force adjust kernel
  rw [smul_smul, exp_shift]
  rw [map_real, map_real, ← smul_add, map_real, smul_comm Complex.I]

lemma raw_limit (v : PathH) : Tendsto (raw v) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun t => decay t * ‖v‖) atTop (𝓝 0) := by
    simpa using decay_limit.mul_const ‖v‖
  apply squeeze_zero (fun t => dist_nonneg) _ hlim
  intro t
  rw [dist_eq_norm, raw, add_sub_cancel_left, U_norm, adjust, norm_smul,
    Real.norm_eq_abs, abs_of_pos (decay_pos t)]
  exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (decay_pos _).le

lemma raw_ne (v : PathH) (hv : ‖v‖ ≤ ‖source‖ / 25) : 0 < ‖raw v 0‖ := by
  have ha := norm_pos_iff.mpr a_ne
  have hi := norm_sub_le (raw v 0) (U 0 (adjust v 0))
  rw [show raw v 0 - U 0 (adjust v 0) = a from add_sub_cancel_right _ _, U_norm,
    adjust, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos _),
    show decay 0 = 1 by simp [decay]] at hi
  linarith [source_norm, v.norm_coe_le_norm 0]

end Ping
