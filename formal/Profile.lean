import Base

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
