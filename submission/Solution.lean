import Mathlib

noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal Laplacian

namespace QuantumPingPong

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev State (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

abbrev Potential (d : ℕ) := (ℝ × Space d) →ᵇ ℝ

/-- The potential is smooth on the closed time half-space and decays uniformly in time. -/
def Admissible {d : ℕ} (V : Potential d) : Prop :=
  ContDiffOn ℝ ∞ (V : ℝ × Space d → ℝ) (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Space d, R < ‖x‖ → ‖V (t, x)‖ < ε

/-- Pointwise multiplication by a bounded continuous multiplier on `L²`. -/
def multiplyState {d : ℕ} (m : Space d → ℂ) (hm : Continuous m)
    {C : ℝ} (hC : ∀ x, ‖m x‖ ≤ C) (u : State d) : State d := by
  have hu := Lp.memLp u
  have hProduct : MemLp (fun x => m x * u x) 2 (volume : Measure (Space d)) := by
    refine hu.of_le_mul (c := C) (hm.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  exact hProduct.toLp _

/-- Multiplication by the spatial potential at time `t`. -/
def potentialMul {d : ℕ} (V : Potential d) (t : ℝ) (u : State d) : State d :=
  multiplyState (fun x => (V (t, x) : ℂ))
    (Complex.continuous_ofReal.comp (V.continuous.comp (continuous_const.prodMk continuous_id)))
    (C := ‖V‖) (fun x => by simpa only [Complex.norm_real] using V.norm_coe_le_norm (t, x)) u

/-- The free propagator `exp(itΔ)`, with Mathlib's `2π` Fourier convention. -/
def freeEvolution {d : ℕ} (t : ℝ) (u : State d) : State d :=
  let fourier := Lp.fourierTransformₗᵢ (Space d) ℂ
  let phase (ξ : Space d) :=
    Complex.exp (Complex.I * ((-t * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
  fourier.symm
    (multiplyState phase (by dsimp [phase]; fun_prop) (C := 1)
      (fun _ => le_of_eq (Complex.norm_exp_I_mul_ofReal _)) (fourier u))

/-- Every frozen Hamiltonian has trivial eigenspaces on its Sobolev domain `H²`. -/
def NoFrozenEigenstates {d : ℕ} (V : Potential d) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ (energy : ℝ) (u : State d),
    let distribution := Lp.toTemperedDistribution u
    TemperedDistribution.MemSobolev 2 2 distribution →
    (-(Δ distribution) + Lp.toTemperedDistribution (potentialMul V t u) =
      (energy : ℂ) • distribution) →
    u = 0

/-- The Schrödinger equation in its `L²` Duhamel formulation. -/
def SolvesSchrodinger {d : ℕ} (V : Potential d) (ψ : ℝ → State d) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      let integrand := fun s => freeEvolution (t - s) (potentialMul V s (ψ s))
      IntervalIntegrable integrand volume 0 t ∧
        ψ t = freeEvolution t (ψ 0) - Complex.I • (∫ s in 0..t, integrand s)

/-- Arbitrarily small tail mass outside a single ball for all nonnegative times. -/
def UniformlyLocalized {d : ℕ} (ψ : ℝ → State d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
    ∀ t : ℝ, 0 ≤ t →
      (∫⁻ x in {x : Space d | R < ‖x‖}, ‖ψ t x‖ₑ ^ 2) < ENNReal.ofReal ε

end QuantumPingPong

end

/- 1. A smooth decaying field and a threshold profile -/

noncomputable section
open MeasureTheory QuantumPingPong
open scoped BoundedContinuousFunction ContDiff ENNReal Laplacian

namespace Ping
abbrev X := Space 1
abbrev H := State 1

def y (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹
def g (x : ℝ) : ℝ := -2 * x * y x
def w (x : ℝ) : ℝ := 6 * y x - 8 * y x ^ 2
def q (t : ℝ) : ℝ := Real.exp (-32 * max t 0)
def field (t x : ℝ) : ℝ := w x + q t * y x

lemma ypos (x : ℝ) : 0 < y x := by unfold y; positivity
lemma yone (x : ℝ) : y x ≤ 1 := by
  unfold y
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

lemma ycancel (x : ℝ) : (1 + x ^ 2) * y x = 1 :=
  mul_inv_cancel₀ (by positivity)

lemma qpos (t : ℝ) : 0 < q t := Real.exp_pos _
lemma qone (t : ℝ) : q t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  linarith [le_max_right t (0 : ℝ)]

lemma field_decay (t x : ℝ) : |field t x| ≤ 7 * y x := by
  have a := ypos x
  have b := yone x
  have c := qpos t
  have d := qone t
  unfold field w
  rw [abs_le]
  constructor <;> nlinarith

lemma field_bound (t x : ℝ) : |field t x| ≤ 7 := by
  exact (field_decay t x).trans (by linarith [yone x])

def V : Potential 1 := BoundedContinuousFunction.mkOfBound
  ⟨fun z => field z.1 (z.2 0), by
    unfold field w q y
    fun_prop (disch := intro z; positivity)⟩ 14 (by
      intro a b
      rw [Real.dist_eq]
      change |field a.1 (a.2 0) - field b.1 (b.2 0)| ≤ 14
      exact (abs_sub _ _).trans (by linarith [field_bound a.1 (a.2 0), field_bound b.1 (b.2 0)]))

lemma V_apply (t : ℝ) (x : X) : V (t,x) = field t (x 0) := rfl

lemma coord (x : X) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem admissible_V : Admissible V := by
  constructor
  · let smooth : ℝ × X → ℝ := fun z =>
      w (z.2 0) + Real.exp (-32 * z.1) * y (z.2 0)
    have h : ContDiff ℝ ∞ smooth := by
      unfold smooth w y
      fun_prop (disch := intro z; positivity)
    apply h.contDiffOn.congr
    intro z hz
    change field z.1 (z.2 0) = _
    simp [field, q, smooth, max_eq_left (show 0 ≤ z.1 from hz.1)]
  · intro ε hε
    refine ⟨7 / ε, by positivity, fun t _ x hx => ?_⟩
    rw [V_apply, Real.norm_eq_abs]
    refine (field_decay _ _).trans_lt ?_
    rw [y, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), ← coord]
    have h := (div_lt_iff₀ hε).mp hx
    have : ‖x‖ < 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    exact h.trans (by rw [mul_comm]; gcongr)

lemma y_deriv (x : ℝ) : HasDerivAt y (g x * y x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)).inv (by change 1 + x ^ 2 ≠ 0; positivity)
  convert h using 1 <;> try rfl
  unfold g y
  try simp only [Pi.pow_apply]
  field_simp
  ring

lemma g_deriv (x : ℝ) : HasDerivAt g (w x - g x ^ 2) x := by
  have h := ((hasDerivAt_id' x).const_mul (-2 : ℝ)).mul (y_deriv x)
  convert h using 1 <;> try rfl
  unfold g w y
  field_simp
  ring

lemma y_second (x : ℝ) : HasDerivAt (deriv y) (w x * y x) x := by
  rw [show deriv y = fun z => g z * y z from funext fun z => (y_deriv z).deriv]
  convert (g_deriv x).mul (y_deriv x) using 1
  ring

end Ping
end

/- 2. Scalar energy and flux inequalities -/

noncomputable section
namespace Ping

/- A real component at a time. With u'' = (V-E)u, the derivative
   of u (u' - g u) is (u'-gu)^2 + (q y-E) u^2. -/
lemma factor (x t E a b : ℝ) :
    b * (b - g x * a) +
      a * ((field t x - E) * a - (w x - g x ^ 2) * a - g x * b) =
      (b - g x * a) ^ 2 + (q t * y x - E) * a ^ 2 := by
  unfold field
  ring

lemma factor_lower (x t E a b : ℝ) (h : E ≤ 0) :
    q t * y x * a ^ 2 ≤
      b * (b - g x * a) +
        a * ((field t x - E) * a - (w x - g x ^ 2) * a - g x * b) := by
  rw [factor]
  nlinarith [sq_nonneg (b - g x * a), mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg a)]

def rate (E : ℝ) := 1 + 50 / E
def weight (E x : ℝ) := Real.exp (rate E * Real.arctan x)

lemma weight_deriv (E x : ℝ) :
    HasDerivAt (weight E) (rate E * y x * weight E x) x := by
  convert ((Real.hasDerivAt_arctan x).const_mul (rate E)).exp using 1 <;> try rfl
  unfold weight y
  try simp only [one_div]
  ring

lemma weight_pos (E x : ℝ) : 0 < weight E x := Real.exp_pos _

lemma weight_upper (E x : ℝ) (h : 0 < E) :
    weight E x ≤ Real.exp (rate E * (Real.pi / 2)) := by
  have hc : 0 < rate E := by unfold rate; positivity
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two x).le hc.le)

lemma mixed (t x a b : ℝ) :
    -(y x * b ^ 2 + 49 * y x * a ^ 2) ≤ 2 * b * (field t x * a) := by
  have ha : |2 * b * (field t x * a)| ≤ y x * b ^ 2 + 49 * y x * a ^ 2 := by
    simp only [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc
      _ ≤ 2 * |b| * (7 * y x * |a|) := by gcongr; exact field_decay _ _
      _ ≤ _ := by
        have h := mul_nonneg (ypos x).le (sq_nonneg (|b| - 7 * |a|))
        rw [sub_sq, mul_pow, sq_abs, sq_abs] at h
        linarith
  exact (abs_le.mp ha).1

lemma flux_lower (t x E a b : ℝ) (h : 0 < E) :
    weight E x * (y x * a ^ 2) ≤
      rate E * y x * weight E x * (b ^ 2 + E * a ^ 2) +
      weight E x * (2 * b * ((field t x - E) * a) + E * (2 * a * b)) := by
  have hy := ypos x
  have hr : rate E * E = E + 50 := by unfold rate; field_simp
  have hc : 1 ≤ rate E := by
    unfold rate
    exact le_add_of_nonneg_right (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ y x * b ^ 2 by positivity)
  have h₂ := mul_nonneg h.le (show 0 ≤ y x * a ^ 2 by positivity)
  have h₃ := congrArg (fun z : ℝ => z * (y x * a ^ 2)) hr
  calc
    _ ≤ weight E x * (rate E * y x * (b ^ 2 + E * a ^ 2) + 2 * b * (field t x * a)) := by
        apply mul_le_mul_of_nonneg_left _ (weight_pos _ _).le
        linarith [mixed t x a b]
    _ = _ := by ring

end Ping
end

/- 3. Absence of real classical square-integrable modes -/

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
end

/- 4. From weak derivatives to continuous representatives on the line -/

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
end

/- 5. Absence of real weak modes -/

noncomputable section
open MeasureTheory Filter
namespace Ping

lemma field_cont (t : ℝ) : Continuous (field t) := by
  unfold field w y
  fun_prop (disch := intro x; positivity)

theorem no_weak_mode (t E : ℝ) (u v : ℝ → ℝ)
    (hu : MemLp u 2) (hv : MemLp v 2)
    (du : Weak u v) (dv : Weak v (fun x => (field t x - E) * u x)) :
    ∀ᵐ x, u x = 0 := by
  have hu' := hu.locallyIntegrable (by norm_num)
  have hv' := hv.locallyIntegrable (by norm_num)
  obtain ⟨a,ha,hua,da⟩ := weak_regular hu' hv' du
  let f := fun x => (field t x - E) * a x
  have hf : Continuous f := ((field_cont t).sub continuous_const).mul ha
  have he : (fun x => (field t x - E) * u x) =ᵐ[volume] f := by
    filter_upwards [hua] with x hx
    simp only [f, hx]
  have hw : Weak v f := by
    intro φ hc hs
    rw [dv φ hc hs]
    congr 1
    exact integral_congr_ae (he.mono fun x hx => congrArg (· * φ x) hx)
  obtain ⟨b,hb,hvb,db⟩ := weak_regular hv' hf.locallyIntegrable hw
  have h0 := no_real_mode t E a b (hu.ae_eq hua) (hv.ae_eq hvb)
    (da b hb hvb) (db f hf .rfl)
  exact hua.mono fun x hx => hx.trans (h0 x)

end Ping
end

/- 6. Testing a complex distribution in the one-dimensional chart -/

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
end

/- 7. No frozen eigenstates on the stated Sobolev domain -/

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
end

/- 8. Strong convergence implies uniform localization -/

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
end

/- 9. Contraction for a backward integral equation -/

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
end

/- 10. Splitting an absolutely convergent future integral -/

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
end

/- 11. Bounded multipliers and the free evolution group -/

noncomputable section
open MeasureTheory QuantumPingPong Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Ping

def mult (m : X → ℂ) (h : Continuous m) {C : ℝ} (hb : ∀ x, ‖m x‖ ≤ C) : H →L[ℂ] H := by
  have he : ∀ u : H, ∀ᵐ x, multiplyState m h hb u x = m x * u x := by
    intro u
    unfold multiplyState
    exact MemLp.coeFn_toLp _
  let f : H →ₗ[ℂ] H := {
    toFun := multiplyState m h hb
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [he (u+v), he u, he v, Lp.coeFn_add u v,
        Lp.coeFn_add (multiplyState m h hb u) (multiplyState m h hb v)] with x ha hu hv hh h'
      simp only [ha, hh, h', Pi.add_apply, hu, hv, mul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [he (c • u), he u, Lp.coeFn_smul c u,
        Lp.coeFn_smul c (multiplyState m h hb u)] with x ha hu hh h'
      simp only [RingHom.id_apply, ha, hh, h', Pi.smul_apply, hu, smul_eq_mul]
      ring }
  refine f.mkContinuous C (fun u => Lp.norm_le_mul_norm_of_ae_le_mul ?_)
  filter_upwards [he u] with x hx
  change ‖multiplyState m h hb u x‖ ≤ _
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

lemma mult_ae (m : X → ℂ) (h : Continuous m) {C : ℝ} (hb : ∀ x, ‖m x‖ ≤ C)
    (u : H) : ∀ᵐ x, mult m h hb u x = m x * u x := by
  change ∀ᵐ x, multiplyState m h hb u x = m x * u x
  unfold multiplyState
  exact MemLp.coeFn_toLp _

lemma l2_square (u : H) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma mult_strong {m : ℝ → X → ℂ} {C : ℝ}
    (hc : ∀ t, Continuous (m t)) (hb : ∀ t x, ‖m t x‖ ≤ C)
    (ht : ∀ x, Continuous (fun t => m t x)) (u : H) :
    Continuous (fun t => mult (m t) (hc t) (hb t) u) := by
  let A := fun t => mult (m t) (hc t) (hb t) u
  rw [continuous_iff_continuousAt]
  intro r
  let f := fun t x => ‖(m t x - m r x) * u x‖ ^ 2
  have hf : Continuous (fun t => ∫ x, f t x) := by
    refine continuous_of_dominated (bound := fun x => (2*C)^2 * ‖u x‖^2)
      (fun t => ?_) (fun t => ?_) ?_ ?_
    · have Hm := (((hc t).sub (hc r)).aestronglyMeasurable.mul
        (Lp.memLp u).aestronglyMeasurable).norm
      simp only [f, sq]
      exact Hm.mul Hm
    · filter_upwards [] with x
      unfold f
      rw [norm_mul, mul_pow]
      have hx : ‖m t x - m r x‖ ≤ 2 * C :=
        (norm_sub_le _ _).trans (by linarith [hb t x,hb r x])
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp
        (Lp.memLp u)).const_mul _
    · exact .of_forall fun x => (((ht x).sub continuous_const).mul continuous_const).norm.pow 2
  have hdist : Continuous (fun t => dist (A t) (A r)) := by
    convert hf.sqrt using 1
    funext t
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (A t - A r)), l2_square]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A t) (A r), mult_ae (m t) (hc t) (hb t) u,
      mult_ae (m r) (hc r) (hb r) u] with x hx ha hb'
    rw [hx, Pi.sub_apply]
    unfold A f
    rw [ha, hb', sub_mul]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa [A] using hdist.tendsto r

def phase (t : ℝ) (x : X) := Complex.exp
  (Complex.I * ((-t * (2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ))

lemma phase_one (t : ℝ) (x : X) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma phase_cont (t : ℝ) : Continuous (phase t) := by unfold phase; fun_prop
def phaseOp (t : ℝ) : H →L[ℂ] H :=
  mult (phase t) (phase_cont t) (fun x => (phase_one t x).le)

def FT := Lp.fourierTransformₗᵢ X ℂ

def U (t : ℝ) : H →L[ℂ] H :=
  FT.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((phaseOp t).comp FT.toContinuousLinearEquiv.toContinuousLinearMap)

lemma U_eq (t : ℝ) (u : H) : U t u = freeEvolution t u := rfl

lemma U_norm (t : ℝ) (u : H) : ‖U t u‖ = ‖u‖ := by
  change ‖FT.symm (phaseOp t (FT u))‖ = _
  rw [FT.symm.norm_map]
  suffices ∀ v : H, ‖phaseOp t v‖ = ‖v‖ by rw [this, FT.norm_map]
  intro v
  have h : ∀ᵐ x, ‖phaseOp t v x‖ = ‖v x‖ := by
    unfold phaseOp
    filter_upwards [mult_ae (phase t) (phase_cont t) (fun x => (phase_one t x).le) v]
      with x hx
    rw [hx, norm_mul, phase_one, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

lemma U_cont (u : H) : Continuous (fun t => U t u) := by
  exact FT.symm.continuous.comp (mult_strong phase_cont (fun t x => (phase_one t x).le)
    (fun x => by unfold phase; fun_prop) (FT u))

lemma U_add (s t : ℝ) (u : H) : U s (U t u) = U (s+t) u := by
  change FT.symm (phaseOp s (FT (FT.symm (phaseOp t (FT u))))) =
    FT.symm (phaseOp (s+t) (FT u))
  rw [FT.apply_symm_apply]
  apply congrArg FT.symm
  apply Lp.ext
  have hh : ∀ t (v : H), ∀ᵐ x, phaseOp t v x = phase t x * v x :=
    fun t v => mult_ae _ _ _ _
  filter_upwards [hh s (phaseOp t (FT u)), hh t (FT u), hh (s+t) (FT u)] with x a b c
  rw [a,b,c,← mul_assoc]
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma U_zero (u : H) : U 0 u = u := by
  change FT.symm (phaseOp 0 (FT u)) = u
  rw [LinearIsometryEquiv.symm_apply_eq]
  apply Lp.ext
  unfold phaseOp
  filter_upwards [mult_ae (phase 0) (phase_cont 0) (fun x => (phase_one 0 x).le) (FT u)]
    with x hx
  simp [hx, phase]

end Ping
end

/- 12. The backward integral operator for this potential -/

noncomputable section
open MeasureTheory QuantumPingPong Filter Topology Set
open scoped BoundedContinuousFunction NNReal
namespace Ping

def P (t : ℝ) : H →L[ℂ] H :=
  mult (fun x => (V (t,x) : ℂ))
    (Complex.continuous_ofReal.comp (V.continuous.comp (continuous_const.prodMk continuous_id)))
    (C := 7) (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, V_apply]
      exact field_bound t (x 0))

lemma P_eq (t : ℝ) (u : H) : P t u = potentialMul V t u := by
  rfl

lemma P_ae (t : ℝ) (u : H) : ∀ᵐ x, P t u x = (V (t,x) : ℂ) * u x := by
  unfold P
  exact mult_ae _ _ _ _

lemma P_bound (t : ℝ) (u : H) : ‖P t u‖ ≤ 7 * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [P_ae t u] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, V_apply]
  exact mul_le_mul_of_nonneg_right (field_bound _ _) (norm_nonneg _)

lemma U_joint : Continuous (fun p : H × ℝ => U p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1 U_cont
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [dist_eq_norm, ← map_sub, U_norm, NNReal.coe_one, one_mul, le_refl]

lemma P_joint : Continuous (fun p : H × ℝ => P p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 7
  · intro u
    unfold P
    apply mult_strong
    intro x
    exact Complex.continuous_ofReal.comp (V.continuous.comp (continuous_id.prodMk continuous_const))
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat]
    exact P_bound _ _

def kernel (b : H) (t s : ℝ) (z : H) : H :=
  decay s • (Complex.I • U (-(t+s)) (P (t+s) (U (t+s) z) + b))

lemma kernel_cont (b : H) :
    Continuous (fun p : ℝ × ℝ × H => kernel b p.1 p.2.1 p.2.2) := by
  let r := fun p : ℝ × ℝ × H => p.1 + p.2.1
  have hr : Continuous r := by unfold r; fun_prop
  have h := U_joint.comp ((P_joint.comp
    ((U_joint.comp (continuous_snd.snd.prodMk hr)).prodMk hr)).add
      (continuous_const (y := b)) |>.prodMk hr.neg)
  exact (show Continuous (fun p : ℝ × ℝ × H => decay p.2.1) by unfold decay; fun_prop).smul
    ((continuous_const (y := Complex.I)).smul h)

lemma kernel_bound (b : H) (t s : ℝ) (z : H) :
    ‖kernel b t s z‖ ≤ decay s * (7 * ‖z‖ + ‖b‖) := by
  rw [kernel, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos s),
    Complex.norm_I, one_mul, U_norm]
  apply mul_le_mul_of_nonneg_left _ (decay_pos s).le
  refine (norm_add_le _ _).trans ?_
  have h := P_bound (t+s) (U (t+s) z)
  rw [U_norm] at h
  exact add_le_add h le_rfl

lemma kernel_lip (b : H) (t s : ℝ) (z w : H) :
    ‖kernel b t s z - kernel b t s w‖ ≤ decay s * (7 * dist z w) := by
  unfold kernel
  rw [← smul_sub, ← smul_sub, ← map_sub, add_sub_add_right_eq_sub, ← map_sub,
    ← map_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos s),
    Complex.norm_I, one_mul, U_norm, dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (decay_pos s).le
  simpa only [U_norm] using P_bound (t+s) (U (t+s) (z-w))

theorem correction (b : H) :
    ∃ v : ℝ →ᵇ H, ‖v‖ ≤ ‖b‖ / 25 ∧
      (∀ t, IntegrableOn (fun s => kernel b t s (v (t+s))) (Ioi 0)) ∧
      ∀ t, v t = ∫ s in Ioi (0:ℝ), kernel b t s (v (t+s)) :=
  future_fixed _ _ (kernel_cont b) (kernel_bound b) (kernel_lip b)

end Ping
end

/- 13. The threshold profile and its distributional Laplacian -/

noncomputable section
open MeasureTheory QuantumPingPong LineDeriv SchwartzMap Filter
open scoped Laplacian
namespace Ping

def amplitude (x : X) := Complex.ofReal (y (chart x))

lemma y_mem : MemLp y 2 := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun x => (y_deriv x).continuousAt
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi : Integrable y := integrable_inv_one_add_sq
  apply hi.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_pos (ypos x)]
  nlinarith [ypos x, yone x]

lemma amp_mem : MemLp amplitude 2 :=
  (y_mem.comp_measurePreserving chart.measurePreserving).continuousLinearMap_comp Complex.ofRealCLM

def a : H := amp_mem.toLp amplitude

lemma a_ae : ⇑a =ᵐ[volume] amplitude := amp_mem.coeFn_toLp

theorem a_ne : a ≠ 0 := by
  intro h
  have he := a_ae.symm
  rw [h] at he
  have hc : Continuous amplitude := Complex.continuous_ofReal.comp
    ((continuous_iff_continuousAt.mpr (fun x => (y_deriv x).continuousAt)).comp chart.continuous)
  have h0 := (Continuous.ae_eq_iff_eq volume hc (continuous_const (y := (0:ℂ)))).mp
    (he.trans (Lp.coeFn_zero ℂ 2 (volume : Measure X)))
  have hx := congrFun h0 (0:X)
  simp [amplitude, y] at hx

def pull (φ : 𝓢(X, ℂ)) (r : ℝ) := φ (chart.symm r)

lemma pull_mem (φ : 𝓢(X, ℂ)) : MemLp (pull φ) 2 :=
  (φ.memLp 2).comp_measurePreserving chart.symm.measurePreserving

lemma pull_deriv (φ : 𝓢(X, ℂ)) (x : ℝ) :
    HasDerivAt (pull φ) (pull (∂_{dir} φ) x) x := by
  have hh : HasLineDerivAt ℝ (⇑φ) (pull (∂_{dir} φ) x) (chart.symm x) dir := by
    unfold pull
    rw [SchwartzMap.lineDerivOp_apply]
    exact φ.differentiableAt.lineDifferentiableAt.hasLineDerivAt
  change HasDerivAt (fun t : ℝ => φ (chart.symm x + t • dir)) _ 0 at hh
  have hs := ((hasDerivAt_id' x).sub_const x)
  have hh' : HasDerivAt (fun t : ℝ => φ (chart.symm x + t • dir))
      (pull (∂_{dir} φ) x) (x-x) := by simpa using hh
  have h := hh'.scomp x (h := fun r => r - x) hs
  have he : ∀ r : ℝ, chart.symm x + (r-x) • dir = chart.symm r := by
    intro r
    apply chart.injective
    simp only [map_add, map_smul, chart_dir, smul_eq_mul, mul_one,
      LinearIsometryEquiv.apply_symm_apply]
    ring
  simp only [Function.comp_def, he, one_smul] at h
  exact h

lemma byparts {f f' : ℝ → ℂ} (hf : MemLp f 2) (hf' : MemLp f' 2)
    (hd : ∀ x, HasDerivAt f (f' x) x) (φ : 𝓢(X, ℂ)) :
    (∫ r, f r * pull (∂_{dir} φ) r) = -∫ r, f' r * pull φ r :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hd x) (fun x _ => pull_deriv φ x)
    (hf.integrable_mul (pull_mem _)) (hf'.integrable_mul (pull_mem _))
    (hf.integrable_mul (pull_mem _))

lemma pair_state (u : H) (φ : 𝓢(X, ℂ)) (f : ℝ → ℂ)
    (he : ∀ᵐ x, u x = f (chart x)) :
    Lp.toTemperedDistribution u φ = ∫ r, f r * pull φ r := by
  rw [Lp.toTemperedDistribution_apply, ← chart.symm.measurePreserving.integral_comp
    chart.symm.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [chart.symm.measurePreserving.quasiMeasurePreserving.ae he] with r hr
  rw [hr, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_comm]
  rfl

theorem station (B : H) (hB : ∀ᵐ x, B x = Complex.ofReal (w (chart x) * y (chart x))) :
    Δ (Lp.toTemperedDistribution a) = Lp.toTemperedDistribution B := by
  let f := fun r => Complex.ofReal (y r)
  let v := fun r => Complex.ofReal (g r * y r)
  let b := fun r => Complex.ofReal (w r * y r)
  have mf : MemLp f 2 := y_mem.continuousLinearMap_comp Complex.ofRealCLM
  have mb : MemLp b 2 := by
    apply ((Lp.memLp B).comp_measurePreserving chart.symm.measurePreserving).ae_eq
    filter_upwards [chart.symm.measurePreserving.quasiMeasurePreserving.ae hB] with r hr
    simp only [Function.comp_apply, hr, LinearIsometryEquiv.apply_symm_apply,b]
  have hf : ∀ x, HasDerivAt f (v x) x := fun x => (y_deriv x).ofReal_comp
  have hv : ∀ x, HasDerivAt v (b x) x := by
    intro x
    have he : deriv y = fun r => g r * y r := funext fun r => (y_deriv r).deriv
    have hh := y_second x
    rw [he] at hh
    exact hh.ofReal_comp
  have mv : MemLp v 2 := by
    apply mf.of_le (continuous_iff_continuousAt.mpr
      (fun x => (hv x).continuousAt)).aestronglyMeasurable
    filter_upwards [] with r
    simp only [v, f, Complex.norm_real, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (g_bound r)
  ext1 φ
  rw [TemperedDistribution.laplacian_apply_apply,
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Fin.sum_univ_one]
  change Lp.toTemperedDistribution a (∂_{dir} (∂_{dir} φ)) = _
  rw [pair_state a _ f a_ae, pair_state B _ b hB, byparts mf mv hf, byparts mv mb hv, neg_neg]

end Ping
end

/- 14. The Fourier symbol of the Laplacian -/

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
end

/- 15. Testing the free evolution and integrating its generator -/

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
end

/- 16. The source, correction, nonzero initial state and limit -/

noncomputable section
open MeasureTheory QuantumPingPong Filter Topology Set
open scoped Laplacian BoundedContinuousFunction
namespace Ping

lemma amp_cont : Continuous amplitude := Complex.continuous_ofReal.comp
  ((continuous_iff_continuousAt.mpr (fun x => (y_deriv x).continuousAt)).comp chart.continuous)

lemma amp_bound (x : X) : ‖amplitude x‖ ≤ 1 := by
  rw [amplitude, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ypos _)]
  exact yone _

def source : H := mult amplitude amp_cont amp_bound a
def background : H := P 0 a - source

lemma source_ae : ∀ᵐ x, source x = amplitude x * a x :=
  mult_ae _ _ _ _

lemma source_norm : ‖source‖ ≤ ‖a‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [source_ae] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (amp_bound x)

lemma background_ae : ∀ᵐ x, background x = (w (chart x) : ℂ) * a x := by
  unfold background
  filter_upwards [Lp.coeFn_sub (P 0 a) source, P_ae 0 a, source_ae] with x hs hp hf
  rw [hs, Pi.sub_apply, hp, hf, V_apply]
  change ((field 0 (chart x) : ℂ) * a x - amplitude x * a x) = _
  simp only [field, q, max_self, mul_zero, Real.exp_zero, one_mul, amplitude,
    Complex.ofReal_add]
  ring

lemma background_laplace :
    Δ (Lp.toTemperedDistribution a) = Lp.toTemperedDistribution background := by
  apply station
  filter_upwards [background_ae, a_ae] with x hx ha
  rw [hx, ha, amplitude, Complex.ofReal_mul]

lemma background_split (t : ℝ) (ht : 0 ≤ t) :
    P t a = background + decay t • source := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add background (decay t • source), Lp.coeFn_smul (decay t) source,
    background_ae, P_ae t a, source_ae] with x hs hc hb hp hf
  rw [hs, Pi.add_apply, hc, Pi.smul_apply, hb, hp, hf, V_apply, Complex.real_smul]
  change (field t (chart x) : ℂ) * a x = _
  simp only [field, q, max_eq_left ht, decay, amplitude, Complex.ofReal_add, Complex.ofReal_mul]
  ring

abbrev PathH := ℝ →ᵇ H
def adjust (v : PathH) (t : ℝ) := decay t • v t
def raw (v : PathH) (t : ℝ) := a + U t (adjust v t)
def force (v : PathH) (r : ℝ) :=
  P r (U r (adjust v r)) + decay r • source
def interaction (v : PathH) (r : ℝ) := Complex.I • U (-r) (force v r)

lemma decay_cont : Continuous decay := by unfold decay; fun_prop
lemma adjust_cont (v : PathH) : Continuous (adjust v) := decay_cont.smul v.continuous
lemma raw_cont (v : PathH) : Continuous (raw v) := by
  have h := U_joint.comp ((adjust_cont v).prodMk continuous_id)
  exact (continuous_const (y := a)).add h
lemma force_cont (v : PathH) : Continuous (force v) :=
  (P_joint.comp ((U_joint.comp ((adjust_cont v).prodMk continuous_id)).prodMk continuous_id)).add
    (decay_cont.smul (continuous_const (y := source)))
lemma U_cont_apply {f : ℝ → H} (hf : Continuous f) :
    Continuous (fun r => U (-r) (f r)) := by
  have h := U_joint.comp (hf.prodMk (show Continuous (fun t : ℝ => -t) by fun_prop))
  exact h

lemma force_cont' (v : PathH) : Continuous (fun r => U (-r) (force v r)) :=
  U_cont_apply (force_cont v)

lemma map_real (L : H →L[ℂ] H) (r : ℝ) (z : H) : L (r • z) = r • L z :=
  map_smul (L.restrictScalars ℝ) r z

lemma interaction_shift (v : PathH) (t s : ℝ) :
    interaction v (t+s) = decay t • kernel source t s (v (t+s)) := by
  unfold interaction force adjust kernel
  rw [smul_smul, exp_shift]
  rw [map_real, map_real, ← smul_add, map_real, smul_comm Complex.I]

lemma raw_limit (v : PathH) : Tendsto (raw v) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun t => decay t * ‖v‖) atTop (𝓝 0) := by
    simpa using decay_limit.mul_const ‖v‖
  apply squeeze_zero (fun t => dist_nonneg) _ hlim
  intro t
  rw [dist_eq_norm, raw, add_sub_cancel_left, U_norm, adjust, norm_smul,
    Real.norm_eq_abs, abs_of_pos (decay_pos t)]
  exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (decay_pos _).le

lemma raw_ne (v : PathH) (hv : ‖v‖ ≤ ‖source‖ / 25) : 0 < ‖raw v 0‖ := by
  have ha := norm_pos_iff.mpr a_ne
  have hi := norm_sub_le (raw v 0) (U 0 (adjust v 0))
  rw [show raw v 0 - U 0 (adjust v 0) = a from add_sub_cancel_right _ _, U_norm,
    adjust, norm_smul, Real.norm_eq_abs, abs_of_pos (decay_pos _),
    show decay 0 = 1 by simp [decay]] at hi
  linarith [source_norm, v.norm_coe_le_norm 0]

end Ping
end

/- 17. The Duhamel identity -/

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
end

/- 18. Normalization and existence -/

noncomputable section
open QuantumPingPong MeasureTheory Filter Topology
namespace Ping

lemma normalize_solves (ψ : ℝ → H) (h : SolvesSchrodinger V ψ) (c : ℂ) :
    SolvesSchrodinger V (fun t => c • ψ t) := by
  refine ⟨(show ContinuousOn (fun _ : ℝ => c) (Set.Ici 0) from continuousOn_const).smul h.1, fun t ht => ?_⟩
  have hh := h.2 t ht
  dsimp only at hh ⊢
  simp_rw [← U_eq, ← P_eq] at hh ⊢
  simp only [map_smul]
  refine ⟨hh.1.smul c, ?_⟩
  rw [intervalIntegral.integral_smul, hh.2, smul_sub, smul_comm c Complex.I]

theorem full :
    ∃ (d : ℕ) (_ : 1 ≤ d) (V : Potential d) (ψ : ℝ → State d),
      Admissible V ∧ NoFrozenEigenstates V ∧ ‖ψ 0‖ = 1 ∧
        SolvesSchrodinger V ψ ∧ UniformlyLocalized ψ := by
  obtain ⟨v,hv,hi,he⟩ := correction source
  let c := (‖raw v 0‖ : ℂ)⁻¹
  have hs := normalize_solves _ (raw_solves v ⟨hi,he⟩) c
  refine ⟨1, le_rfl, V, fun t => c • raw v t, admissible_V, no_frozen, ?_, hs, ?_⟩
  · rw [norm_smul, show ‖c‖ = ‖raw v 0‖⁻¹ by simp [c]]
    exact inv_mul_cancel₀ (raw_ne v hv).ne'
  · exact localized_of_limit hs.1 (tendsto_const_nhds.smul (raw_limit v))
end Ping
end

noncomputable section

open QuantumPingPong in
/-- An affirmative answer to Soffer's quantum ping-pong question. -/
theorem exists_quantum_ping_pong :
    ∃ (d : ℕ) (_ : 1 ≤ d) (V : Potential d) (ψ : ℝ → State d),
      Admissible V ∧ NoFrozenEigenstates V ∧ ‖ψ 0‖ = 1 ∧
        SolvesSchrodinger V ψ ∧ UniformlyLocalized ψ := by
  exact Ping.full

end
