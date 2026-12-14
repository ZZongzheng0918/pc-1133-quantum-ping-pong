import Base

noncomputable section
open MeasureTheory QuantumPingPong Filter Set Topology
open scoped ENNReal NNReal

namespace Ping
variable {d : ℕ}

def nearCutoff (δ R : ℝ) : Set (State d) :=
  {u | ∃ (g : Space d → ℂ) (hg : MemLp g 2),
    (∀ x, R < ‖x‖ → g x = 0) ∧ dist u (hg.toLp g) < δ}

lemma open_cutoff (δ R : ℝ) : IsOpen (nearCutoff (d := d) δ R) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨g, hg, hs, hu⟩
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds
    (show u ∈ Metric.ball (hg.toLp g) δ from hu))
    (fun _ hv => ⟨g, hg, hs, hv⟩)

lemma mono_cutoff (δ : ℝ) : Monotone (nearCutoff (d := d) δ) := by
  rintro R S hrs u ⟨g, hg, hs, hu⟩
  exact ⟨g, hg, fun x hx => hs x (hrs.trans_lt hx), hu⟩

lemma cover_cutoff (δ : ℝ) (hd : 0 < δ) (u : State d) :
    ∃ R, u ∈ nearCutoff δ R := by
  obtain ⟨g, hs, he, -, hg⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hd))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp
    (show IsCompact (tsupport g) from hs).isBounded
  refine ⟨R, g, hg, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have hl := Metric.mem_closedBall.mp (hR (subset_closure
      (show x ∈ Function.support g from hn)))
    rw [dist_zero_right] at hl
    exact hx.not_ge hl
  · rw [Lp.dist_def]
    have hsub : (⇑u - ⇑(hg.toLp g)) =ᵐ[volume] (⇑u - g) := by
      filter_upwards [hg.coeFn_toLp] with x hx
      simp only [Pi.sub_apply, hx]
    rw [eLpNorm_congr_ae hsub]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (half_pos hd).le] at hle
    exact hle.trans_lt (half_lt_self hd)

lemma square_tail (u : State d) (s : Set (Space d)) :
    (∫⁻ x in s, ‖u x‖ₑ ^ 2) = eLpNorm u 2 (volume.restrict s) ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    ((Lp.memLp u).restrict s).aestronglyMeasurable
  norm_num at h
  exact h.symm

lemma small_tail (u : State d) (δ R : ℝ) (h : u ∈ nearCutoff δ R) :
    (∫⁻ x in {x | R < ‖x‖}, ‖u x‖ₑ ^ 2) ≤ ENNReal.ofReal (δ ^ 2) := by
  obtain ⟨g, hg, hs, hu⟩ := h
  let s := {x : Space d | R < ‖x‖}
  have hm : MeasurableSet s := measurableSet_lt measurable_const measurable_norm
  have he : ⇑u =ᵐ[volume.restrict s] (⇑u - ⇑(hg.toLp g)) := by
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hg.coeFn_toLp] with x hx he
    simp only [Pi.sub_apply, he, hs x hx, sub_zero]
  have hl : eLpNorm u 2 (volume.restrict s) ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_congr_ae he]
    apply (eLpNorm_restrict_le _ _ _ _).trans
    rw [← Lp.edist_def, Lp.edist_dist]
    exact ENNReal.ofReal_le_ofReal hu.le
  rw [square_tail, ENNReal.ofReal_pow (le_trans dist_nonneg hu.le)]
  exact pow_le_pow_left' hl 2

theorem localized_of_limit {ψ : ℝ → State d} {a : State d}
    (hc : ContinuousOn ψ (Ici 0)) (ht : Tendsto ψ atTop (𝓝 a)) :
    UniformlyLocalized ψ := by
  intro ε hε
  let δ := Real.sqrt ε / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : δ ^ 2 < ε := by unfold δ; nlinarith [Real.sq_sqrt hε.le]
  obtain ⟨A, ha⟩ := cover_cutoff δ hd a
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually ((open_cutoff δ A).mem_nhds ha))
  have hk := isCompact_Icc.image_of_continuousOn
    (hc.mono (show Icc (0 : ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self))
  obtain ⟨B, hB⟩ := hk.elim_directed_cover (nearCutoff δ) (open_cutoff δ)
    (fun u _ => mem_iUnion.2 (cover_cutoff δ hd u)) (mono_cutoff δ).directed_le
  refine ⟨max 0 (max A B), le_max_left _ _, fun t h0 => ?_⟩
  refine (small_tail (ψ t) δ _ ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall)
  rcases le_total T t with ht' | ht'
  · exact mono_cutoff δ (le_trans (le_max_left A B) (le_max_right 0 _)) (hT t ht')
  · exact mono_cutoff δ (le_trans (le_max_right A B) (le_max_right 0 _))
      (hB ⟨t, ⟨h0, ht'⟩, rfl⟩)

end Ping
