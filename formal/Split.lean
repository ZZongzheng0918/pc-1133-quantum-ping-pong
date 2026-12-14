import Volterra
noncomputable section
open MeasureTheory Set Filter Topology
namespace Ping
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The two improper integrals are already in the interaction representation. -/
theorem split_future (b : ℝ → G) (hb : Continuous b)
    (hi : IntegrableOn b (Ioi 0)) (t : ℝ)
    (ht : IntegrableOn (fun s => b (t+s)) (Ioi 0)) :
    (∫ s in Ioi (0:ℝ), b (t+s)) =
      (∫ s in Ioi (0:ℝ), b s) - ∫ s in (0:ℝ)..t, b s := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_atTop_add_const_left atTop t (tendsto_id (α := ℝ) (x := atTop)))
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 ht (tendsto_id (α := ℝ) (x := atTop))
  refine tendsto_nhds_unique h2 ((h1.sub_const (∫ s in (0:ℝ)..t, b s)).congr ?_)
  intro R
  change (∫ s in (0:ℝ)..(t+R), b s) - (∫ s in (0:ℝ)..t, b s) =
    ∫ s in (0:ℝ)..R, b (t+s)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hb.intervalIntegrable (μ := volume) 0 t) (hb.intervalIntegrable t (t+R))
  rw [← h, add_sub_cancel_left]
  simp_rw [add_comm t]
  rw [intervalIntegral.integral_comp_add_right, zero_add]

lemma exp_shift (t s : ℝ) : decay t * decay s = decay (t+s) := by
  unfold decay
  rw [← Real.exp_add, mul_add]

lemma decay_limit : Tendsto decay atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => -32 * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  exact Real.tendsto_exp_atBot.comp hh

end Ping
