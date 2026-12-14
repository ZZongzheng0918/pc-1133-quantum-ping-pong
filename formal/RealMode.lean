import Weak
import Exclusion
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
