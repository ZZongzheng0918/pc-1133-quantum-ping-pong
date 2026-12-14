import Profile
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
