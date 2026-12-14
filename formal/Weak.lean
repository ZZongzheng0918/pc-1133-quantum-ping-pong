import Mathlib

noncomputable section
open MeasureTheory Set Filter Function Topology
open scoped ContDiff Interval
namespace Ping

def Weak (u v : ℝ → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u x * deriv φ x) = -(∫ x, v x * φ x)

lemma cutoff_interval {φ : ℝ → ℝ} (h : HasCompactSupport φ) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ tsupport φ ⊆ Ioo a b := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (show IsCompact (tsupport φ) from h).isBounded
  refine ⟨-(|r| + 1), |r| + 1, by linarith [abs_nonneg r], by positivity, ?_⟩
  intro x hx
  have hh := Metric.mem_closedBall.mp (hr hx)
  rw [dist_zero_right, Real.norm_eq_abs, abs_le] at hh
  constructor <;> linarith [le_abs_self r]

lemma test_primitive {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hi : ∫ x, φ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ deriv ψ = φ := by
  obtain ⟨a,b,ha,hb,h⟩ := cutoff_interval hs
  let ψ := fun x => ∫ t in a..x, φ t
  have hd : ∀ x, HasDerivAt ψ (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.continuous.intervalIntegrable _ _)
      (hc.continuous.stronglyMeasurableAtFilter _ _) hc.continuous.continuousAt
  have he : deriv ψ = φ := funext fun x => (hd x).deriv
  refine ⟨ψ, contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, he.symm ▸ hc⟩, ?_, he⟩
  apply HasCompactSupport.intro (K := Icc a b) isCompact_Icc
  intro x hx
  rcases not_and_or.mp (show ¬ (a ≤ x ∧ x ≤ b) from hx) with hl | hr
  · have hx' := lt_of_not_ge hl
    unfold ψ
    rw [intervalIntegral.integral_symm]
    have heq : Set.EqOn φ (fun _ => 0) (Icc x a) := by
      intro z hz
      by_contra hn
      exact (h (subset_closure (show z ∈ support φ from hn))).1.not_ge hz.2
    rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le hx'.le] :
      Set.EqOn φ (fun _ => 0) (uIcc x a))]
    simp
  · unfold ψ
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hi]
    intro z hz
    exact ⟨(h (subset_closure hz)).1, ((h (subset_closure hz)).2.trans (lt_of_not_ge hr)).le⟩

def prim (v : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, v t

lemma int_loc {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) (a b : ℝ) :
    IntervalIntegrable v volume a b :=
  intervalIntegrable_iff.mpr ((hv.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

lemma cont_prim {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    Continuous (prim v) := intervalIntegral.continuous_primitive (int_loc hv) 0

lemma weak_prim {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) : Weak (prim v) v := by
  intro φ hc hs
  obtain ⟨a,b,ha,hb,h⟩ := cutoff_interval hs
  have hab := ha.trans hb
  have hz : 0 ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨ha.le, hb.le⟩
  have hf : AbsolutelyContinuousOnInterval (prim v) a b :=
    (int_loc hv a b).absolutelyContinuousOnInterval_intervalIntegral hz
  have hg : AbsolutelyContinuousOnInterval φ a b :=
    (hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
  have h1 : φ a = 0 := by
    by_contra hn
    exact lt_irrefl a (h (subset_closure (show a ∈ support φ from hn))).1
  have h2 : φ b = 0 := by
    by_contra hn
    exact lt_irrefl b (h (subset_closure (show b ∈ support φ from hn))).2
  have hd : (∫ x in a..b, deriv (prim v) x * φ x) = ∫ x in a..b, v x * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hv] with x hx
    intro _
    exact congrArg (· * φ x) (hx 0).deriv
  have hL : support (fun x => prim v x * deriv φ x) ⊆ Ioc a b := by
    intro x hx
    have hn : deriv φ x ≠ 0 := (mul_ne_zero_iff.mp (show prim v x * deriv φ x ≠ 0 from hx)).2
    exact Ioo_subset_Ioc_self (h (support_deriv_subset hn))
  have hR : support (fun x => v x * φ x) ⊆ Ioc a b := by
    intro x hx
    have hn : φ x ≠ 0 := (mul_ne_zero_iff.mp (show v x * φ x ≠ 0 from hx)).2
    exact Ioo_subset_Ioc_self (h (subset_closure hn))
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hL,
    ← intervalIntegral.integral_eq_integral_of_support_subset hR,
    hf.integral_mul_deriv_eq_deriv_mul hg, hd, h1, h2]
  ring


lemma prod_int {u φ : ℝ → ℝ} (hu : LocallyIntegrable u volume)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) :=
  hu.integrable_smul_right_of_hasCompactSupport hc hs

lemma weak_const {u : ℝ → ℝ} (hu : LocallyIntegrable u volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * deriv φ x) = 0) :
    ∃ C : ℝ, ∀ᵐ x, u x = C := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let ρ := b.normed volume
  have hd : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hk : HasCompactSupport ρ := b.hasCompactSupport_normed
  have h1 : ∫ x, ρ x = 1 := b.integral_normed
  let C := ∫ x, u x * ρ x
  refine ⟨C, ae_eq_of_integral_contDiff_smul_eq hu
    (show LocallyIntegrable (fun _ : ℝ => C) volume from continuous_const.locallyIntegrable) ?_⟩
  intro φ hc hs
  let m := ∫ x, φ x
  let z := fun x => φ x - m * ρ x
  have hz : ContDiff ℝ ∞ z := hc.sub (contDiff_const.mul hd)
  have hzs : HasCompactSupport z :=
    hs.sub (hk.mul_left (f := fun _ => m))
  have hzm : ∫ x, z x = 0 := by
    unfold z
    rw [integral_sub (hc.continuous.integrable_of_hasCompactSupport hs)
      ((hd.continuous.integrable_of_hasCompactSupport hk).const_mul m), integral_const_mul, h1]
    simp [m]
  obtain ⟨ψ, hψ, hsψ, heψ⟩ := test_primitive hz hzs hzm
  have hh := h ψ hψ hsψ
  rw [heψ, show (fun x => u x * z x) =
    (fun x => u x * φ x - m * (u x * ρ x)) from funext (fun x => by unfold z; ring),
    integral_sub (prod_int hu hc.continuous hs) ((prod_int hu hd.continuous hk).const_mul m),
    integral_const_mul] at hh
  simp only [smul_eq_mul]
  rw [integral_mul_const]
  calc
    _ = ∫ x, u x * φ x := by simp only [mul_comm]
    _ = _ := sub_eq_zero.mp hh

theorem weak_rep {u v : ℝ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume) (h : Weak u v) :
    ∃ C : ℝ, ∀ᵐ x, u x = C + prim v x := by
  have hp := (cont_prim hv).locallyIntegrable (μ := volume)
  obtain ⟨C,hC⟩ := weak_const (hu.sub hp) (by
    intro φ hc hs
    have hdc := (contDiff_infty_iff_deriv.mp hc).2.continuous
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (prod_int hu hdc hs.deriv) (prod_int hp hdc hs.deriv),
      h φ hc hs, weak_prim hv φ hc hs, sub_self])
  exact ⟨C, hC.mono fun _ hx => sub_eq_iff_eq_add.mp hx⟩

lemma weak_regular {u v : ℝ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume) (h : Weak u v) :
    ∃ f : ℝ → ℝ, Continuous f ∧ u =ᵐ[volume] f ∧
      ∀ g : ℝ → ℝ, Continuous g → v =ᵐ[volume] g → ∀ x, HasDerivAt f (g x) x := by
  obtain ⟨C,hC⟩ := weak_rep hu hv h
  refine ⟨fun x => C + prim v x, continuous_const.add (cont_prim hv), hC, ?_⟩
  intro g hc he x
  have he' : prim v = prim g := by
    funext y
    exact intervalIntegral.integral_congr_ae (he.mono fun _ hz _ => hz)
  rw [he']
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add C

end Ping
