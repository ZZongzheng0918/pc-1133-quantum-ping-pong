import Source
noncomputable section
open MeasureTheory QuantumPingPong Filter Topology Set
open scoped BoundedContinuousFunction
namespace Ping

def Fixed (v : PathH) : Prop :=
  (∀ t, IntegrableOn (fun s => kernel source t s (v (t+s))) (Ioi 0)) ∧
    ∀ t, v t = ∫ s in Ioi (0:ℝ), kernel source t s (v (t+s))

lemma adjusted (v : PathH) (hv : Fixed v) (t : ℝ) :
    adjust v t = adjust v 0 - Complex.I • ∫ r in (0:ℝ)..t, U (-r) (force v r) := by
  have hi : ∀ r, IntegrableOn (fun s => interaction v (r+s)) (Ioi 0) := by
    intro r
    simp_rw [interaction_shift]
    exact Integrable.smul (decay r) (hv.1 r)
  have he : ∀ r, (∫ s in Ioi (0:ℝ), interaction v (r+s)) = adjust v r := by
    intro r
    simp_rw [interaction_shift]
    rw [integral_smul, ← hv.2 r]
    rfl
  have h0 : IntegrableOn (interaction v) (Ioi 0) := by simpa only [zero_add] using hi 0
  have he0 : (∫ s in Ioi (0:ℝ), interaction v s) = adjust v 0 := by
    simpa only [zero_add] using he 0
  have hc : Continuous (interaction v) :=
    (continuous_const (y := Complex.I)).smul (force_cont' v)
  rw [← he t, split_future _ hc h0 t (hi t), he0]
  unfold interaction
  rw [intervalIntegral.integral_smul]

lemma raw_force (v : PathH) (r : ℝ) (hr : 0 ≤ r) :
    P r (raw v r) = background + force v r := by
  rw [raw, map_add, background_split r hr, force]
  abel

def driver (v : PathH) (r : ℝ) := U (-r) (P r (raw v r))

lemma driver_cont (v : PathH) : Continuous (driver v) := by
  have hp := P_joint.comp ((raw_cont v).prodMk continuous_id)
  exact U_cont_apply (f := fun r => P r (raw v r)) hp

lemma integral_driver (v : PathH) (t : ℝ) (ht : 0 ≤ t) :
    (∫ r in (0:ℝ)..t, driver v r) =
      (∫ r in (0:ℝ)..t, U (-r) background) + ∫ r in (0:ℝ)..t, U (-r) (force v r) := by
  have hc : Continuous (fun r => U (-r) background) := (U_cont background).comp continuous_neg
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable 0 t)
    ((force_cont' v).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  rw [driver, raw_force v r hr.1, map_add]

lemma interaction_raw (v : PathH) (t : ℝ) :
    U (-t) (raw v t) = U (-t) a + adjust v t := by
  rw [raw, map_add, U_add, neg_add_cancel, U_zero]

lemma raw_duhamel (v : PathH) (hv : Fixed v) (t : ℝ) (ht : 0 ≤ t) :
    raw v t = U t (raw v 0) - Complex.I •
      ∫ r in (0:ℝ)..t, U (t-r) (P r (raw v r)) := by
  have hh : U (-t) (raw v t) = raw v 0 - Complex.I • ∫ r in (0:ℝ)..t, driver v r := by
    rw [interaction_raw, stationary_integral a background background_laplace,
      adjusted v hv t, integral_driver v t ht, smul_add,
      show raw v 0 = a + adjust v 0 by rw [raw, U_zero]]
    abel
  have h := congrArg (fun z => U t z) hh
  change U t (U (-t) (raw v t)) = U t _ at h
  rw [U_add, add_neg_cancel, U_zero, map_sub, map_smul,
    ← (U t).intervalIntegral_comp_comm ((driver_cont v).intervalIntegrable 0 t)] at h
  simpa only [driver, U_add, sub_eq_add_neg] using h

lemma raw_solves (v : PathH) (hv : Fixed v) : SolvesSchrodinger V (raw v) := by
  refine ⟨(raw_cont v).continuousOn, fun t ht => ?_⟩
  dsimp only
  simp_rw [← P_eq, ← U_eq]
  refine ⟨?_, raw_duhamel v hv t ht⟩
  have hp := P_joint.comp ((raw_cont v).prodMk continuous_id)
  have h := U_joint.comp (hp.prodMk ((continuous_const (y := t)).sub continuous_id))
  exact h.intervalIntegrable 0 t

end Ping
