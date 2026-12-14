import Flux

noncomputable section
open MeasureTheory Set Filter
namespace Ping

lemma monotone_zero {F : ℝ → ℝ} (h : Monotone F) (hF : Integrable F) (x : ℝ) :
    F x = 0 := by
  rcases lt_trichotomy (F x) 0 with hn | he | hp
  · have hi : IntegrableOn (fun _ => F x) (Iic x) := by
      apply (hF.restrict (s := Iic x)).mono aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hn, abs_of_neg ((h hz).trans_lt hn)]
      exact neg_le_neg (h hz)
    simp [integrableOn_const_iff, hn.ne] at hi
  · exact he
  · have hi : IntegrableOn (fun _ => F x) (Ici x) := by
      apply (hF.restrict (s := Ici x)).mono aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (hp.trans_le (h hz))]
      exact h hz
    simp [integrableOn_const_iff, hp.ne'] at hi

lemma vanish {F D c u : ℝ → ℝ} (hF : Integrable F)
    (hd : ∀ x, HasDerivAt F (D x) x) (hc : ∀ x, 0 < c x)
    (hl : ∀ x, c x * (u x) ^ 2 ≤ D x) : ∀ x, u x = 0 := by
  have hm := monotone_of_hasDerivAt_nonneg hd
    (fun x => le_trans (mul_nonneg (hc x).le (sq_nonneg _)) (hl x))
  have h0 : F = fun _ => 0 := funext (monotone_zero hm hF)
  intro x
  have hx := hd x
  rw [h0] at hx
  have hz := hx.unique (hasDerivAt_const x (0 : ℝ))
  by_contra hn
  exact (not_lt_of_ge ((hl x).trans hz.le)) (mul_pos (hc x) (sq_pos_of_ne_zero hn))

lemma g_bound (x : ℝ) : ‖g x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, g, abs_mul, abs_of_pos (ypos x), abs_mul]
  norm_num
  have h : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  exact (mul_le_mul_of_nonneg_right h (ypos x).le).trans (ycancel x).le

theorem no_real_mode (t E : ℝ) (u v : ℝ → ℝ)
    (hu : MemLp u 2) (hv : MemLp v 2)
    (du : ∀ x, HasDerivAt u (v x) x)
    (dv : ∀ x, HasDerivAt v ((field t x - E) * u x) x) :
    ∀ x, u x = 0 := by
  rcases le_or_gt E 0 with he | he
  · let F := fun x => u x * (v x - g x * u x)
    have hi : Integrable F := by
      have hg : Continuous g := continuous_iff_continuousAt.2 fun x => (g_deriv x).continuousAt
      have h := (hu.integrable_mul hv).sub
        (hu.integrable_sq.bdd_mul hg.aestronglyMeasurable (.of_forall g_bound))
      apply h.congr
      filter_upwards [] with x
      simp only [Pi.sub_apply, Pi.mul_apply, F]
      ring
    exact vanish hi (fun x => (du x).mul ((dv x).sub ((g_deriv x).mul (du x))))
      (fun x => mul_pos (qpos t) (ypos x)) (fun x => by simpa only [← sub_add_eq_sub_sub] using factor_lower x t E (u x) (v x) he)
  · let F := fun x => weight E x * (v x ^ 2 + E * (u x ^ 2))
    have hi : Integrable F := by
      have hw : Continuous (weight E) :=
        continuous_iff_continuousAt.2 fun x => (weight_deriv E x).continuousAt
      apply (hv.integrable_sq.add (hu.integrable_sq.const_mul E)).bdd_mul
        (c := Real.exp (rate E * (Real.pi / 2))) hw.aestronglyMeasurable
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
      exact weight_upper _ _ he
    apply vanish (c := fun x => weight E x * y x) hi
      (fun x => (weight_deriv E x).mul
        (((dv x).pow 2).add (((du x).pow 2).const_mul E)))
      (fun x => mul_pos (weight_pos _ _) (ypos _))
    intro x
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using
      flux_lower t x E (u x) (v x) he

end Ping
