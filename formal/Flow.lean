import Mult
import Split
import Localization
noncomputable section
open MeasureTheory QuantumPingPong Filter Topology Set
open scoped BoundedContinuousFunction NNReal
namespace Ping

def P (t : ℝ) : H →L[ℂ] H :=
  mult (fun x => (V (t,x) : ℂ))
    (Complex.continuous_ofReal.comp (V.continuous.comp (continuous_const.prodMk continuous_id)))
    (C := 7) (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, V_apply]
      exact field_bound t (x 0))

lemma P_eq (t : ℝ) (u : H) : P t u = potentialMul V t u := by
  rfl

lemma P_ae (t : ℝ) (u : H) : ∀ᵐ x, P t u x = (V (t,x) : ℂ) * u x := by
  unfold P
  exact mult_ae _ _ _ _

lemma P_bound (t : ℝ) (u : H) : ‖P t u‖ ≤ 7 * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [P_ae t u] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, V_apply]
  exact mul_le_mul_of_nonneg_right (field_bound _ _) (norm_nonneg _)

lemma U_joint : Continuous (fun p : H × ℝ => U p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1 U_cont
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [dist_eq_norm, ← map_sub, U_norm, NNReal.coe_one, one_mul, le_refl]

lemma P_joint : Continuous (fun p : H × ℝ => P p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 7
  · intro u
    unfold P
    apply mult_strong
    intro x
    exact Complex.continuous_ofReal.comp (V.continuous.comp (continuous_id.prodMk continuous_const))
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat]
    exact P_bound _ _

def kernel (b : H) (t s : ℝ) (z : H) : H :=
  decay s • (Complex.I • U (-(t+s)) (P (t+s) (U (t+s) z) + b))

lemma kernel_cont (b : H) :
    Continuous (fun p : ℝ × ℝ × H => kernel b p.1 p.2.1 p.2.2) := by
  let r := fun p : ℝ × ℝ × H => p.1 + p.2.1
  have hr : Continuous r := by unfold r; fun_prop
  have h := U_joint.comp ((P_joint.comp
    ((U_joint.comp (continuous_snd.snd.prodMk hr)).prodMk hr)).add
      (continuous_const (y := b)) |>.prodMk hr.neg)
  exact (show Continuous (fun p : ℝ × ℝ × H => decay p.2.1) by unfold decay; fun_prop).smul
    ((continuous_const (y := Complex.I)).smul h)

lemma kernel_bound (b : H) (t s : ℝ) (z : H) :
    ‖kernel b t s z‖ ≤ decay s * (7 * ‖z‖ + ‖b‖) := by
  rw [kernel, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos s),
    Complex.norm_I, one_mul, U_norm]
  apply mul_le_mul_of_nonneg_left _ (decay_pos s).le
  refine (norm_add_le _ _).trans ?_
  have h := P_bound (t+s) (U (t+s) z)
  rw [U_norm] at h
  exact add_le_add h le_rfl

lemma kernel_lip (b : H) (t s : ℝ) (z w : H) :
    ‖kernel b t s z - kernel b t s w‖ ≤ decay s * (7 * dist z w) := by
  unfold kernel
  rw [← smul_sub, ← smul_sub, ← map_sub, add_sub_add_right_eq_sub, ← map_sub,
    ← map_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos s),
    Complex.norm_I, one_mul, U_norm, dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (decay_pos s).le
  simpa only [U_norm] using P_bound (t+s) (U (t+s) (z-w))

theorem correction (b : H) :
    ∃ v : ℝ →ᵇ H, ‖v‖ ≤ ‖b‖ / 25 ∧
      (∀ t, IntegrableOn (fun s => kernel b t s (v (t+s))) (Ioi 0)) ∧
      ∀ t, v t = ∫ s in Ioi (0:ℝ), kernel b t s (v (t+s)) :=
  future_fixed _ _ (kernel_cont b) (kernel_bound b) (kernel_lip b)

end Ping
