import SlabHeat3D.M4KerTail
import SlabHeat3D.M4DescENegl

/-!
# M4: the kernel integrals of the descent error

`negl_descE` needs the tail `∫_{U_*}^{nB}g_0` negligible and the head `∫_0^{U_*}g_0` coarse, for the
integrable decay `g_0=\mathrm{kerG}` of `ker_decay_S` (`L,c_{mix},a,σ` uniform): by `kerG_tail_le` the
tail is `\le Lc_{mix}a^4σ^2\cdot13(1+U_*)^{-1/13}`, and `(1+U_*)^{-1/13}\le n^{-1/130000}`
(`negl_delay_Ustar`); the head is `\le13Lc_{mix}a^4σ^2`.
-/

namespace SlabHeat3D
open Filter Topology EulerSum

variable {nS : ℕ → ℕ}

theorem kerG_nonneg {L mc a σ : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) (t : ℝ) : 0 ≤ kerG L mc a σ t := by
  unfold kerG; positivity

theorem negl_kerG_tail (hn : Tendsto nS atTop atTop) {L mc a σ : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc)
    {BS : ℕ → ℝ} (hB : ∀ j,Ustar (nS j) ≤ nS j*BS j) :
    Negl nS (fun j => ∫ t in Ustar (nS j)..nS j*BS j,kerG L mc a σ t) := by
  refine ((negl_delay_Ustar hn).mul_coarse hn (Coarse.const hn (L*mc*(a^4*σ^2)*13))).mono
    (Eventually.of_forall fun j => ?_)
  have h0 := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) (hB j) fun t _ => kerG_nonneg (a:=a) (σ:=σ) hL hmc t
  have h1 := kerG_tail_le (a:=a) (σ:=σ) hL hmc (Ustar_nonneg (nS j)) (hB j)
  have hd := (delay193_pos (Ustar_nonneg (nS j))).le
  rw [abs_of_nonneg h0,abs_of_nonneg (mul_nonneg hd (by positivity))]
  unfold delay193 at hd ⊢
  linarith

theorem coarse_kerG_head (hn : Tendsto nS atTop atTop) {L mc a σ : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) :
    Coarse nS (fun j => ∫ t in (0)..Ustar (nS j),kerG L mc a σ t) := by
  refine (Coarse.const hn (L*mc*(a^4*σ^2)*13)).mono (Eventually.of_forall fun j => ?_)
  have h0 := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) (Ustar_nonneg (nS j)) fun t _ => kerG_nonneg (a:=a) (σ:=σ) hL hmc t
  have h1 := kerG_tail_le (a:=a) (σ:=σ) hL hmc le_rfl (Ustar_nonneg (nS j))
  rw [abs_of_nonneg h0,abs_of_nonneg (by positivity)]
  simp only [add_zero,Real.one_rpow,mul_one] at h1
  linarith

end SlabHeat3D
