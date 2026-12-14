import Profile
import Weak

noncomputable section
open MeasureTheory QuantumPingPong LineDeriv SchwartzMap Filter
open scoped ContDiff Laplacian
namespace Ping

def chart : X ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ => t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv t := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    have h := coord x
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), norm_nonneg x, sq_abs (x 0)]

def dir := EuclideanSpace.basisFun (Fin 1) ℝ 0

lemma chart_dir : chart dir = 1 := by
  change dir 0 = 1
  simp [dir, EuclideanSpace.basisFun_apply]

lemma lap_dir (T : 𝓢'(X, ℂ)) : Δ T = ∂_{dir} (∂_{dir} T) := by
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Fin.sum_univ_one, dir]

def component (L : ℂ →L[ℝ] ℝ) (u : H) (r : ℝ) := L (u (chart.symm r))

lemma component_mem (L : ℂ →L[ℝ] ℝ) (u : H) : MemLp (component L u) 2 :=
  ((Lp.memLp u).comp_measurePreserving chart.symm.measurePreserving).continuousLinearMap_comp L

lemma test_chart (φ : ℝ → ℝ) (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ Φ : 𝓢(X,ℂ), (∀ x, Φ x = (φ (chart x) : ℂ)) ∧
      ∀ x, (∂_{dir} Φ) x = Complex.ofReal (deriv φ (chart x)) := by
  let f := fun x : X => (φ (chart x) : ℂ)
  have hfc : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hc.comp chart.contDiff)
  have hfs : HasCompactSupport f := by
    apply (hs.comp_homeomorph chart.toHomeomorph).mono'
    intro x hx
    apply subset_closure
    change φ (chart x) ≠ 0
    simpa only [Function.mem_support, f, Ne, Complex.ofReal_eq_zero] using hx
  refine ⟨hfs.toSchwartzMap hfc, fun x => rfl, fun x => ?_⟩
  rw [SchwartzMap.lineDerivOp_apply]
  apply HasLineDerivAt.lineDeriv
  change HasDerivAt (fun t : ℝ => (φ (chart (x + t • dir)) : ℂ)) _ 0
  simp only [map_add, map_smul, chart_dir, smul_eq_mul, mul_one]
  have hh := ((hc.differentiable (by simp)) (chart x + 0)).hasDerivAt.ofReal_comp
  simpa [Function.comp_def] using (hh.scomp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (chart x)))

lemma pairing_component (L : ℂ →L[ℝ] ℝ) (u : H) (φ : ℝ → ℝ)
    (hc : Continuous φ) (hs : HasCompactSupport φ)
    (Φ : 𝓢(X,ℂ)) (he : ∀ x, Φ x = (φ (chart x) : ℂ)) :
    L (Lp.toTemperedDistribution u Φ) = ∫ r, component L u r * φ r := by
  rw [Lp.toTemperedDistribution_apply, ← chart.symm.measurePreserving.integral_comp
    chart.symm.toHomeomorph.measurableEmbedding]
  simp only [he, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, ← Complex.real_smul]
  have hi : Integrable (fun r => φ r • u (chart.symm r)) :=
    (((Lp.memLp u).comp_measurePreserving chart.symm.measurePreserving).locallyIntegrable
      (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hs
  rw [← L.integral_comp_comm hi]
  simp only [component, map_smul, smul_eq_mul, mul_comm]

lemma weak_component (L : ℂ →L[ℝ] ℝ) (u v : H)
    (h : ∂_{dir} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) :
    Weak (component L u) (component L v) := by
  intro φ hc hs
  obtain ⟨Φ, hΦ, hd⟩ := test_chart φ hc hs
  rw [← pairing_component L v φ hc.continuous hs Φ hΦ,
    ← pairing_component L u (deriv φ) (contDiff_infty_iff_deriv.mp hc).2.continuous
      hs.deriv _ hd, ← h, TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    map_neg, neg_neg]

end Ping
