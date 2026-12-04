import SlabHeat3D.SlabCovarianceModes
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace SlabHeat3D
open Complex
noncomputable section

/-- For positive real part there is a unique decaying bulk root.
No estimate of distance to the spectral bands is assumed. -/
theorem unique_decaying_root {d : ℝ} (hd : 0≤d) {z : ℂ} (hz : 0<z.re) :
    ∃! ρ : ℂ,ρ≠0 ∧ ‖ρ‖<1 ∧ ρ+ρ⁻¹=2+(d:ℂ)+z^2 := by
  let D := 2+(d:ℂ)+z^2
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (D^2-4) (by decide : 0<2)
  let p := (D+s)/2
  let q := (D-s)/2
  have prod : p*q=1 := by dsimp only [p,q]; linear_combination -hs/4
  have sum : p+q=D := by dsimp only [p,q]; ring
  have hp : p≠0 := by intro h; simp [h] at prod
  have hq : q≠0 := by intro h; simp [h] at prod
  have inv : q=p⁻¹ := by rw [←one_div]; exact (eq_div_iff hp).mpr ((mul_comm _ _).trans prod)
  have pchar : p+p⁻¹=D := by rwa [←inv]
  have qchar : q+q⁻¹=D := by rw [inv,inv_inv,add_comm]; exact pchar
  have away : ‖p‖≠1 := by
    intro unit
    have ns : normSq p=1 := by rw [Complex.normSq_eq_norm_sq,unit,one_pow]
    have im := congrArg Complex.im pchar
    change (p+p⁻¹).im=(2+(d:ℂ)+z^2).im at im
    simp [Complex.inv_im,ns,pow_two,Complex.mul_im] at im
    have zim : z.im=0 := by
      have h : z.re*z.im=0 := by linarith only [im,mul_comm z.im z.re]
      exact (mul_eq_zero.mp h).resolve_left hz.ne'
    have re := congrArg Complex.re pchar
    change (p+p⁻¹).re=(2+(d:ℂ)+z^2).re at re
    simp [Complex.inv_re,ns,pow_two,Complex.mul_re,zim] at re
    nlinarith only [re,(Complex.re_le_norm p).trans unit.le,hd,sq_pos_of_pos hz]
  have ex : ∃ ρ : ℂ,ρ≠0 ∧ ‖ρ‖<1 ∧ ρ+ρ⁻¹=D := by
    rcases lt_or_gt_of_ne away with h|h
    · exact ⟨p,hp,h,pchar⟩
    · exact ⟨q,hq,by rw [inv,norm_inv]; exact inv_lt_one_of_one_lt₀ h,qchar⟩
  obtain ⟨ρ,h0,h1,he⟩ := ex
  refine ⟨ρ,⟨h0,h1,he⟩,?_⟩; intro w ⟨w0,w1,we⟩
  have id : (w-ρ)*(w*ρ-1)=0 := by
    have e : w+w⁻¹=ρ+ρ⁻¹ := we.trans he.symm
    field_simp [w0,h0] at e
    linear_combination e
  rcases mul_eq_zero.mp id with same|bad
  · exact sub_eq_zero.mp same
  · have m := congrArg norm (sub_eq_zero.mp bad)
    rw [norm_mul,norm_one] at m
    have b : ‖w‖*‖ρ‖<1 := (mul_le_mul_of_nonneg_left h1.le (norm_nonneg w)).trans_lt (by simpa using w1)
    exact False.elim (b.ne m)

theorem decaying_root_off_threshold {ρ : ℂ} (h : ‖ρ‖<1) : 1-ρ^2≠0 := by
  intro b; have k := congrArg norm (sub_eq_zero.mp b)
  rw [norm_one,norm_pow] at k
  nlinarith only [k,mul_pos (sub_pos.mpr h) (by linarith only [norm_nonneg ρ] : 0<1+‖ρ‖)]

def normalBackground {M : ℕ} [NeZero M] (ν ε c : ℝ) (k : Face M) :=
  ν^2+3*ε*c+(4-2*Real.cos (transverseFrequency k.1)-2*Real.cos (transverseFrequency k.2))

theorem normal_background_nonneg {M : ℕ} [NeZero M] {ν ε c : ℝ} (hε : 0≤ε) (hc : 0≤c) (k : Face M) :
    0≤normalBackground ν ε c k := by
  unfold normalBackground
  nlinarith only [sq_nonneg ν,mul_nonneg hε hc,Real.cos_le_one (transverseFrequency k.1),Real.cos_le_one (transverseFrequency k.2)]

end
end SlabHeat3D
