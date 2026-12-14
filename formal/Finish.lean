import Equation
import Frozen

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
