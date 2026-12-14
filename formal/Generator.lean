import Symbol

noncomputable section
open MeasureTheory QuantumPingPong Filter Topology
open scoped Laplacian InnerProductSpace
namespace Ping

lemma phase_deriv (x : X) (t : ℝ) :
    HasDerivAt (fun s => phase (-s) x)
      (phase (-t) x * (Complex.I * (kappa x : ℂ))) t := by
  have h := (((hasDerivAt_id' t).mul_const (kappa x)).ofReal_comp.const_mul
    Complex.I).cexp
  simpa only [phase, neg_neg, kappa, mul_assoc, one_mul] using h

def probe (z f : H) (t : ℝ) (x : X) := phase (-t) x * inner ℂ (z x) (FT f x)

lemma probe_norm (z f : H) (t : ℝ) (x : X) :
    ‖probe z f t x‖ = ‖inner ℂ (z x) (FT f x)‖ := by
  rw [probe, norm_mul, phase_one, one_mul]

lemma probe_int (z f : H) (t : ℝ) : Integrable (probe z f t) := by
  have hi : Integrable (fun x => inner ℂ (z x) (FT f x)) := L2.integrable_inner z (FT f)
  apply hi.mono ((phase_cont (-t)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  exact .of_forall fun x => (probe_norm z f t x).le

def testL (z : H) : H →L[ℂ] ℂ :=
  (innerSL ℂ z).comp FT.toContinuousLinearEquiv.toContinuousLinearMap

lemma probe_eval (z f : H) (t : ℝ) :
    (∫ x, probe z f t x) = testL z (U (-t) f) := by
  change _ = inner ℂ z (FT (FT.symm (phaseOp (-t) (FT f))))
  rw [FT.apply_symm_apply, L2.inner_def]
  apply integral_congr_ae
  have ht : ∀ᵐ x, phaseOp (-t) (FT f) x = phase (-t) x * FT f x := mult_ae _ _ _ _
  filter_upwards [ht] with x hx
  rw [hx]
  exact (inner_smul_right (z x) (FT f x) (phase (-t) x)).symm

lemma weak_generator (u B : H)
    (he : Δ (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution B) (z : H) (t : ℝ) :
    HasDerivAt (fun r => testL z (U (-r) u)) (testL z ((-Complex.I) • U (-t) B)) t := by
  let D := fun r x => -Complex.I * probe z B r x
  have hi : Integrable (fun x => inner ℂ (z x) (FT B x)) := L2.integrable_inner z (FT B)
  have hd : ∀ᵐ x, ∀ r ∈ Set.univ, HasDerivAt (fun s => probe z u s x) (D r x) r := by
    filter_upwards [spectral_symbol u B he] with x hx
    intro r _
    have h : inner ℂ (z x) (FT B x) =
        -(kappa x : ℂ) * inner ℂ (z x) (FT u x) := by
      rw [hx]
      exact inner_smul_right _ _ _
    convert (phase_deriv x r).mul_const (inner ℂ (z x) (FT u x)) using 1 <;> try rfl
    unfold D probe
    rw [h]
    ring
  have hb : ∀ᵐ x, ∀ r ∈ Set.univ, ‖D r x‖ ≤ ‖inner ℂ (z x) (FT B x)‖ := by
    filter_upwards [] with x
    intro r _
    simp only [D, norm_mul, norm_neg, Complex.norm_I, one_mul, probe_norm, le_refl]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := probe z u) (F' := D) (x₀ := t) (s := Set.univ) Filter.univ_mem
    (.of_forall fun r => (probe_int z u r).aestronglyMeasurable)
    (probe_int z u t) ((probe_int z B t).const_mul (-Complex.I)).aestronglyMeasurable
    hb hi.norm hd).2
  simpa only [D, integral_const_mul, probe_eval, map_smul, smul_eq_mul] using h

lemma stationary_integral (u B : H)
    (he : Δ (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution B) (t : ℝ) :
    U (-t) u = u - Complex.I • ∫ r in (0 : ℝ)..t, U (-r) B := by
  have hc : Continuous (fun r => U (-r) B) := (U_cont B).comp continuous_neg
  apply FT.injective
  apply ext_inner_left ℂ
  intro z
  change testL z (U (-t) u) = testL z _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := t) (fun r _ => weak_generator u B he z r)
    (((testL z).continuous.comp ((continuous_const (y := -Complex.I)).smul hc)).intervalIntegrable _ _)
  rw [neg_zero, U_zero] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [intervalIntegral.integral_const_mul, (testL z).intervalIntegral_comp_comm
    (hc.intervalIntegrable 0 t)] at h
  rw [map_sub, map_smul, smul_eq_mul]
  linear_combination -h

end Ping
