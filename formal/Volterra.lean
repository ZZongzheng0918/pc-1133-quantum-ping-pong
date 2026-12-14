import Mathlib

noncomputable section
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction NNReal
namespace Ping

def decay (s : ℝ) := Real.exp (-32 * s)

lemma decay_pos (s : ℝ) : 0 < decay s := Real.exp_pos _

lemma decay_int : IntegrableOn decay (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by norm_num : (-32 : ℝ) < 0) 0

lemma decay_mass : ∫ s in Ioi (0 : ℝ), decay s = 1 / 32 := by
  unfold decay
  rw [integral_exp_mul_Ioi (by norm_num : (-32 : ℝ) < 0)]
  norm_num

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
lemma estimate_future {f : ℝ → G} (C : ℝ) (h : ∀ s, ‖f s‖ ≤ decay s * C) :
    ‖∫ s in Ioi (0 : ℝ), f s‖ ≤ C / 32 := by
  have hh := norm_integral_le_of_norm_le
    (show Integrable (fun s => decay s * C) (volume.restrict (Ioi 0)) from
      decay_int.mul_const C) (f := f) (.of_forall h)
  rw [integral_mul_const, decay_mass] at hh
  linarith

/-- Backward integral with a bounded source. The constant A bounds the source. -/
theorem future_fixed (A : ℝ) (K : ℝ → ℝ → G → G)
    (hc : Continuous (fun p : ℝ × ℝ × G => K p.1 p.2.1 p.2.2))
    (hb : ∀ t s z, ‖K t s z‖ ≤ decay s * (7 * ‖z‖ + A))
    (hl : ∀ t s z w, ‖K t s z - K t s w‖ ≤ decay s * (7 * dist z w)) :
    ∃ v : ℝ →ᵇ G, ‖v‖ ≤ A / 25 ∧
      (∀ t, IntegrableOn (fun s => K t s (v (t+s))) (Ioi 0)) ∧
      ∀ t, v t = ∫ s in Ioi (0:ℝ), K t s (v (t+s)) := by
  let F := fun (v : ℝ →ᵇ G) (t s : ℝ) => K t s (v (t+s))
  let M := fun (v : ℝ →ᵇ G) => 7 * ‖v‖ + A
  have fb : ∀ v t s, ‖F v t s‖ ≤ decay s * M v := by
    intro v t s
    refine (hb t s _).trans (mul_le_mul_of_nonneg_left ?_ (decay_pos s).le)
    unfold M
    linarith [v.norm_coe_le_norm (t + s)]
  have fc : ∀ v t, Continuous (F v t) := by
    intro v t
    exact hc.comp (show Continuous (fun s => (t, s, v (t + s))) by fun_prop)
  have fi : ∀ v t, IntegrableOn (F v t) (Ioi 0) := by
    intro v t
    exact (decay_int.mul_const (M v)).mono' (fc v t).aestronglyMeasurable
      (.of_forall (fb v t))
  let I := fun (v : ℝ →ᵇ G) (t : ℝ) => ∫ s in Ioi (0 : ℝ), F v t s
  have ib : ∀ v t, ‖I v t‖ ≤ M v / 32 := fun v t => estimate_future _ (fb v t)
  have ic : ∀ v, Continuous (I v) := by
    intro v
    exact continuous_of_dominated (F := F v)
      (fun t => (fc v t).aestronglyMeasurable) (fun t => .of_forall (fb v t))
      (decay_int.mul_const (M v)) (.of_forall (fun s =>
        hc.comp (show Continuous (fun t => (t, s, v (t + s))) by fun_prop)))
  let T : (ℝ →ᵇ G) → (ℝ →ᵇ G) := fun v =>
    BoundedContinuousFunction.mkOfBound ⟨I v, ic v⟩ (M v / 32 + M v / 32) (by
      intro x y
      change dist (I v x) (I v y) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (ib v x) (ib v y)))
  have ht : ContractingWith (7 / 32 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    change dist (I v t) (I w t) ≤ _
    rw [dist_eq_norm]
    unfold I
    rw [← integral_sub (fi v t) (fi w t)]
    refine (estimate_future (7 * dist v w) (fun s => ?_)).trans ?_
    · refine (hl t s _ _).trans (mul_le_mul_of_nonneg_left ?_ (decay_pos s).le)
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
        (by norm_num)
    · push_cast
      exact le_of_eq (by ring)
  obtain ⟨v,hv,_⟩ := ht.exists_fixedPoint 0 (edist_ne_top _ _)
  have hv' : ∀ t, v t = I v t := by
    intro t
    exact congrArg (fun k : ℝ →ᵇ G => k t) hv.symm
  have hM : ‖v‖ ≤ M v / 32 := by
    have h0 : 0 ≤ M v / 32 := (norm_nonneg _).trans (ib v 0)
    exact (BoundedContinuousFunction.norm_le h0).mpr fun t => hv' t ▸ ib v t
  refine ⟨v, ?_, fi v, hv'⟩
  unfold M at hM
  linarith
end Ping
