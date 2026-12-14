import Chart
import RealMode

noncomputable section
open MeasureTheory QuantumPingPong LineDeriv SchwartzMap Filter
open scoped Laplacian
namespace Ping

lemma potential_ae {d : ℕ} (P : Potential d) (t : ℝ) (u : State d) :
    ∀ᵐ x, potentialMul P t u x = (P (t,x) : ℂ) * u x := by
  unfold potentialMul multiplyState
  exact MemLp.coeFn_toLp _

lemma component_eq (t E : ℝ) (u : H) (L : ℂ →L[ℝ] ℝ) :
    component L (potentialMul V t u - (E : ℂ) • u) =ᵐ[volume]
      (fun r => (field t r - E) * component L u r) := by
  have ht : ∀ᵐ x, (potentialMul V t u - (E : ℂ) • u : H) x =
      (field t (chart x) - E) • u x := by
    filter_upwards [Lp.coeFn_sub (potentialMul V t u) ((E : ℂ) • u),
      Lp.coeFn_smul (E : ℂ) u, potential_ae V t u] with x hs hm hp
    rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hp, Complex.real_smul, Complex.ofReal_sub,
      sub_mul, smul_eq_mul, V_apply]
    rfl
  filter_upwards [chart.symm.measurePreserving.quasiMeasurePreserving.ae ht] with r hr
  unfold component
  rw [hr, LinearIsometryEquiv.apply_symm_apply, map_smul, smul_eq_mul]

lemma component_vanish (t E : ℝ) (u v : H)
    (hd : ∂_{dir} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v)
    (hd' : ∂_{dir} (Lp.toTemperedDistribution v) =
      Lp.toTemperedDistribution (potentialMul V t u - (E : ℂ) • u))
    (L : ℂ →L[ℝ] ℝ) : ∀ᵐ x, L (u x) = 0 := by
  have hw : Weak (component L v) (fun x => (field t x - E) * component L u x) := by
    intro φ hc hs
    rw [weak_component L v _ hd' φ hc hs]
    congr 1
    exact integral_congr_ae ((component_eq t E u L).mono fun x hx => congrArg (· * φ x) hx)
  have hz := no_weak_mode t E _ _ (component_mem L u) (component_mem L v)
    (weak_component L u v hd) hw
  filter_upwards [chart.measurePreserving.quasiMeasurePreserving.ae hz] with x hx
  simpa only [component, LinearIsometryEquiv.symm_apply_apply] using hx

theorem no_frozen : NoFrozenEigenstates V := by
  intro t _ E u
  dsimp only
  intro hu he
  have hq : TemperedDistribution.MemSobolev 0 2 (∂_{dir} (Lp.toTemperedDistribution u)) :=
    (hu.lineDerivOp (m := dir)).mono (by norm_num)
  obtain ⟨v,hv⟩ := TemperedDistribution.memSobolev_zero_iff.mp hq
  rw [lap_dir, hv] at he
  have h2 : ∂_{dir} (Lp.toTemperedDistribution v) =
      Lp.toTemperedDistribution (potentialMul V t u - (E : ℂ) • u) := by
    rw [← Lp.toTemperedDistributionCLM_apply (potentialMul V t u - (E : ℂ) • u), map_sub, map_smul,
      Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply]
    exact eq_sub_iff_add_eq.mpr (by rw [← he]; abel)
  apply Lp.ext
  filter_upwards [component_vanish t E u v hv h2 Complex.reCLM,
    component_vanish t E u v hv h2 Complex.imCLM, Lp.coeFn_zero ℂ 2 (volume : Measure X)]
    with x hr hi hz
  rw [hz]
  exact Complex.ext hr hi

end Ping
