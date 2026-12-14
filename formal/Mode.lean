import Chart
import Exclusion

noncomputable section
open MeasureTheory QuantumPingPong LineDeriv SchwartzMap Filter
open scoped Laplacian
namespace Ping

def amplitude (x : X) := Complex.ofReal (y (chart x))

lemma y_mem : MemLp y 2 := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun x => (y_deriv x).continuousAt
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi : Integrable y := integrable_inv_one_add_sq
  apply hi.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_pos (ypos x)]
  nlinarith [ypos x, yone x]

lemma amp_mem : MemLp amplitude 2 :=
  (y_mem.comp_measurePreserving chart.measurePreserving).continuousLinearMap_comp Complex.ofRealCLM

def a : H := amp_mem.toLp amplitude

lemma a_ae : ⇑a =ᵐ[volume] amplitude := amp_mem.coeFn_toLp

theorem a_ne : a ≠ 0 := by
  intro h
  have he := a_ae.symm
  rw [h] at he
  have hc : Continuous amplitude := Complex.continuous_ofReal.comp
    ((continuous_iff_continuousAt.mpr (fun x => (y_deriv x).continuousAt)).comp chart.continuous)
  have h0 := (Continuous.ae_eq_iff_eq volume hc (continuous_const (y := (0:ℂ)))).mp
    (he.trans (Lp.coeFn_zero ℂ 2 (volume : Measure X)))
  have hx := congrFun h0 (0:X)
  simp [amplitude, y] at hx

def pull (φ : 𝓢(X, ℂ)) (r : ℝ) := φ (chart.symm r)

lemma pull_mem (φ : 𝓢(X, ℂ)) : MemLp (pull φ) 2 :=
  (φ.memLp 2).comp_measurePreserving chart.symm.measurePreserving

lemma pull_deriv (φ : 𝓢(X, ℂ)) (x : ℝ) :
    HasDerivAt (pull φ) (pull (∂_{dir} φ) x) x := by
  have hh : HasLineDerivAt ℝ (⇑φ) (pull (∂_{dir} φ) x) (chart.symm x) dir := by
    unfold pull
    rw [SchwartzMap.lineDerivOp_apply]
    exact φ.differentiableAt.lineDifferentiableAt.hasLineDerivAt
  change HasDerivAt (fun t : ℝ => φ (chart.symm x + t • dir)) _ 0 at hh
  have hs := ((hasDerivAt_id' x).sub_const x)
  have hh' : HasDerivAt (fun t : ℝ => φ (chart.symm x + t • dir))
      (pull (∂_{dir} φ) x) (x-x) := by simpa using hh
  have h := hh'.scomp x (h := fun r => r - x) hs
  have he : ∀ r : ℝ, chart.symm x + (r-x) • dir = chart.symm r := by
    intro r
    apply chart.injective
    simp only [map_add, map_smul, chart_dir, smul_eq_mul, mul_one,
      LinearIsometryEquiv.apply_symm_apply]
    ring
  simp only [Function.comp_def, he, one_smul] at h
  exact h

lemma byparts {f f' : ℝ → ℂ} (hf : MemLp f 2) (hf' : MemLp f' 2)
    (hd : ∀ x, HasDerivAt f (f' x) x) (φ : 𝓢(X, ℂ)) :
    (∫ r, f r * pull (∂_{dir} φ) r) = -∫ r, f' r * pull φ r :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hd x) (fun x _ => pull_deriv φ x)
    (hf.integrable_mul (pull_mem _)) (hf'.integrable_mul (pull_mem _))
    (hf.integrable_mul (pull_mem _))

lemma pair_state (u : H) (φ : 𝓢(X, ℂ)) (f : ℝ → ℂ)
    (he : ∀ᵐ x, u x = f (chart x)) :
    Lp.toTemperedDistribution u φ = ∫ r, f r * pull φ r := by
  rw [Lp.toTemperedDistribution_apply, ← chart.symm.measurePreserving.integral_comp
    chart.symm.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [chart.symm.measurePreserving.quasiMeasurePreserving.ae he] with r hr
  rw [hr, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_comm]
  rfl

theorem station (B : H) (hB : ∀ᵐ x, B x = Complex.ofReal (w (chart x) * y (chart x))) :
    Δ (Lp.toTemperedDistribution a) = Lp.toTemperedDistribution B := by
  let f := fun r => Complex.ofReal (y r)
  let v := fun r => Complex.ofReal (g r * y r)
  let b := fun r => Complex.ofReal (w r * y r)
  have mf : MemLp f 2 := y_mem.continuousLinearMap_comp Complex.ofRealCLM
  have mb : MemLp b 2 := by
    apply ((Lp.memLp B).comp_measurePreserving chart.symm.measurePreserving).ae_eq
    filter_upwards [chart.symm.measurePreserving.quasiMeasurePreserving.ae hB] with r hr
    simp only [Function.comp_apply, hr, LinearIsometryEquiv.apply_symm_apply,b]
  have hf : ∀ x, HasDerivAt f (v x) x := fun x => (y_deriv x).ofReal_comp
  have hv : ∀ x, HasDerivAt v (b x) x := by
    intro x
    have he : deriv y = fun r => g r * y r := funext fun r => (y_deriv r).deriv
    have hh := y_second x
    rw [he] at hh
    exact hh.ofReal_comp
  have mv : MemLp v 2 := by
    apply mf.of_le (continuous_iff_continuousAt.mpr
      (fun x => (hv x).continuousAt)).aestronglyMeasurable
    filter_upwards [] with r
    simp only [v, f, Complex.norm_real, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (g_bound r)
  ext1 φ
  rw [TemperedDistribution.laplacian_apply_apply,
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Fin.sum_univ_one]
  change Lp.toTemperedDistribution a (∂_{dir} (∂_{dir} φ)) = _
  rw [pair_state a _ f a_ae, pair_state B _ b hB, byparts mf mv hf, byparts mv mb hv, neg_neg]

end Ping
