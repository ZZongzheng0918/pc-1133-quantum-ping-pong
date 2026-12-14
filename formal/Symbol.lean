import Chart
import Mult

noncomputable section
open MeasureTheory QuantumPingPong LineDeriv SchwartzMap FourierTransform Filter
open scoped Laplacian ContDiff
namespace Ping

def kappa (x : X) := (2 * Real.pi) ^ 2 * ‖x‖ ^ 2

lemma spectral_symbol (u B : H)
    (he : Δ (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution B) :
    ∀ᵐ x, FT B x = -(kappa x : ℂ) * FT u x := by
  have hl : LocallyIntegrable (fun x => -(kappa x : ℂ) * FT u x) volume := by
    rw [locallyIntegrable_iff]
    intro K hk
    exact IntegrableOn.continuousOn_mul
      (show Continuous (fun x => -(kappa x : ℂ)) by unfold kappa; fun_prop).continuousOn
      (((Lp.memLp (FT u)).locallyIntegrable (by norm_num)).integrableOn_isCompact hk) hk
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (FT B)).locallyIntegrable (by norm_num)) hl ?_
  intro φ hc hs
  have hfc : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hc
  have hfs : HasCompactSupport (fun x => (φ x : ℂ)) := by
    apply hs.mono'
    intro x hx
    apply subset_closure
    simpa only [Function.mem_support, Ne, Complex.ofReal_eq_zero] using hx
  let Φ := hfs.toSchwartzMap hfc
  have eq : (∫ x, φ x • FT B x) = Lp.toTemperedDistribution (𝓕 B) Φ := by
    rw [Lp.toTemperedDistribution_apply]
    simp only [Complex.real_smul, smul_eq_mul]
    rfl
  rw [eq, ← Lp.fourier_toTemperedDistribution_eq, ← he, lap_dir,
    TemperedDistribution.fourier_lineDerivOp_eq,
    TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq]
  let m := fun x : X => Complex.ofReal (inner ℝ x dir)
  have hm : m.HasTemperateGrowth := by unfold m; fun_prop
  let φ₁ := SchwartzMap.smulLeftCLM ℂ m Φ
  let φ₂ := SchwartzMap.smulLeftCLM ℂ m φ₁
  let c : ℂ := 2 * Real.pi * Complex.I
  change c • (c • Lp.toTemperedDistribution (FT u) φ₂) = _
  rw [Lp.toTemperedDistribution_apply, smul_eq_mul, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hdir : inner ℝ x dir = x 0 := EuclideanSpace.inner_basisFun_real (Fin 1) x 0
  have hΦ : Φ x = (φ x : ℂ) := rfl
  unfold φ₂ φ₁
  rw [SchwartzMap.smulLeftCLM_apply_apply hm,
    SchwartzMap.smulLeftCLM_apply_apply hm, hΦ, Complex.real_smul]
  simp only [smul_eq_mul, c, m, hdir, kappa, coord]
  push_cast
  linear_combination (4 * (Real.pi:ℂ)^2 * (x 0 : ℂ)^2 * (φ x : ℂ) * FT u x) * Complex.I_sq
end Ping
