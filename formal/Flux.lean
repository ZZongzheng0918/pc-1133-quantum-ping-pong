import Profile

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
