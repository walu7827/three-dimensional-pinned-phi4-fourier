import SlabHeat3D.HartreeImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Filter

def harmonic (n : ℤ) (t : ℝ) := Complex.exp ((n:ℂ)*t*I)

theorem harmonic_norm (n : ℤ) (t : ℝ) : ‖harmonic n t‖=1 := by
  simp [harmonic,Complex.norm_exp]

def spectralWeight (r : ℝ) (n : ℤ) := Real.exp (-r*|(n:ℝ)|)
def spectralMass (r : ℝ) := 1+∑' n : ℤ,spectralWeight r n

theorem spectral_mass_pos (r : ℝ) : 0<spectralMass r :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (fun _ => (Real.exp_pos _).le))

/-- One finite set works for every member of a strip ball, including
complex slices of a three-angle amplitude. Any enlargement works too. -/
theorem uniform_harmonic_tail {r δ : ℝ} (rp : 0<r) (dp : 0<δ) :
    ∃ S : Finset ℤ,∀ T : Finset ℤ,S⊆T → ∀ {K : ℝ},0≤K → ∀ {f : ℂ → ℂ},StripData r K f →
    ∀ t : ℝ,‖f t-∑ n ∈ T,modeCoeff f n*harmonic n t‖≤K*δ := by
  have ws : Summable (spectralWeight r) := summable_abs_exponential rp
  obtain ⟨S,close⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ws.hasSum δ dp)
  refine ⟨S,?_⟩
  intro T st K kp f hf t
  let U := (↑T : Set ℤ)ᶜ
  have e := close T st
  rw [Real.dist_eq,abs_sub_comm,←ws.sum_add_tsum_compl (s:=T),add_sub_cancel_left] at e
  have h : HasSum (fun n => modeCoeff f n*harmonic n t) (f t) := strip_fourier_series rp hf t
  rw [←h.tsum_eq,←h.summable.sum_add_tsum_compl (s:=T),add_sub_cancel_left]
  have sm := h.summable.subtype U
  apply (norm_tsum_le_tsum_norm sm.norm).trans
  have b (n : U) : ‖modeCoeff f n*harmonic n t‖≤K*spectralWeight r n := by
    rw [norm_mul,harmonic_norm,mul_one]
    exact mode_coefficient_decay rp hf _
  apply (sm.norm.tsum_le_tsum b ((ws.subtype U).mul_left K)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans e.le) kp

theorem grid_mean_dist {M : ℕ} [NeZero M] (k : ZMod M) {f g : ℂ → ℂ} {D : ℝ}
    (h : ∀ t : ℝ,‖f t-g t‖≤D) : ‖gridMean k f-gridMean k g‖≤D := by
  have mp : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
  rw [gridMean,gridMean,←sub_div,←sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ mp]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => D) (fun j _ => ?_)).trans_eq
  · simp [ZMod.card,mul_comm]
  · rw [←mul_sub,norm_mul,AddChar.norm_apply,one_mul]
    exact h _

end
end SlabHeat3D
