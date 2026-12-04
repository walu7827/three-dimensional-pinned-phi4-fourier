import SlabHeat3D.FiniteMirrorHolomorphy
import SlabHeat3D.HartreeTimeReconstruction
namespace SlabHeat3D
open Complex Metric Set Finset
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

def staticMirrorCircle {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (i j : Site n M) (J : ℕ) (r t : ℝ) : ℂ :=
  (2*(Real.pi:ℂ)*I)⁻¹ * ∮ z in C(0,r), -Complex.exp (z*t)*siteFiniteGreen hν hε hs i j z J/z

/-- The minus sign is inherited from the position resolvent. The positively
oriented zero circle cancels the static term of the same finite reconstruction. -/
theorem physical_static_mirror_circle {ν : ℝ} (hν : 0<ν) :
    ∃ R E : ℝ,0<R ∧ 0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
    (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (i j : Site n M) (J : ℕ) (t r : ℝ),0<r → r≤R →
    staticMirrorCircle hν hε hs i j J r t= -siteFiniteGreen hν hε hs i j 0 J := by
  obtain ⟨σ,E,sp,Ep,sm,hol⟩ := physical_finite_mirror_strip hν
  let R := min σ (ν/2)
  have rp : 0<R := lt_min sp (by positivity)
  refine ⟨R,E,rp,Ep,sm,?_⟩
  intro n M inst ε hε he hs i j J t r hr rR
  let G := fun z => siteFiniteGreen hν hε hs i j z J
  let F := fun z : ℂ => -Complex.exp (z*t)*G z
  have diff : DifferentiableOn ℂ F (closedBall 0 r) := by
    intro z hz
    have small : ‖z‖≤r := by simpa using hz
    have strip := (Complex.abs_re_le_norm z).trans (small.trans (rR.trans (min_le_left _ _)))
    have ib := (Complex.abs_im_le_norm z).trans (small.trans (rR.trans (min_le_right _ _)))
    have im : z.im^2<ν^2 := by nlinarith only [sq_abs z.im,pow_le_pow_left₀ (abs_nonneg z.im) ib 2,sq_pos_of_pos hν]
    have H (k : Face M) : DifferentiableAt ℂ (finiteModeValue hν hε hs k j.1 i.1 J) z :=
      hol n M ε hε he hs k j.1 i.1 J z strip (Or.inr (Or.inl (im.trans_le (physical_background_interval hν hε he hs k).1)))
    have hG : DifferentiableAt ℂ G z := by
      change DifferentiableAt ℂ (fun w => (∑ k : Face M,faceCharacter k (i.2-j.2)*finiteModeValue hν hε hs k j.1 i.1 J w)/(M:ℂ)^2) z
      apply DifferentiableAt.div_const
      exact DifferentiableAt.fun_sum (fun k _ => (H k).const_mul _)
    apply DifferentiableAt.differentiableWithinAt
    exact (((differentiableAt_id.mul_const (t:ℂ)).cexp).neg.mul hG)
  have eq := diff.circleIntegral_sub_inv_smul (w:=0) (mem_ball_self hr)
  have factor : (2*(Real.pi:ℂ)*I)≠0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  change (2*(Real.pi:ℂ)*I)⁻¹*(∮ z in C(0,r),F z/z)= -G 0
  simp only [sub_zero,smul_eq_mul,←div_eq_inv_mul] at eq
  rw [eq,←mul_assoc,inv_mul_cancel₀ factor,one_mul]
  simp [F]

/-- Simultaneous choice for the actual uncut time estimate and cancellation
of its own finite static addend. No cut jump or contour shift is presumed. -/
theorem physical_hartree_reconstruction_with_static_circle {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E c D R : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<D ∧ 0<R ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      ‖(positionReading U U⁻¹ t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤D*Real.exp (-c*(n:ℝ)) ∧
      ∀ r : ℝ,0<r → r≤R →
        siteFiniteGreen hν hε hs i j 0 J+staticMirrorCircle hν hε hs i j J r t=0 := by
  obtain ⟨η,e,c,D,ep,sp,sm,cp,dp,J,N,jp,time⟩ := physical_hartree_time_reconstruction hν hb
  obtain ⟨R,e',rp,sp',_,circle⟩ := physical_static_mirror_circle hν
  refine ⟨η,min e e',c,D,R,ep,lt_min sp sp',(by linarith only [min_le_left e e',sm]),cp,dp,rp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw _ _
  refine ⟨time n M hn ε hε (he.trans (min_le_left _ _)) hs i j t ht hw,?_⟩
  intro r hr hR
  rw [circle n M ε hε (he.trans (min_le_right _ _)) hs i j J t r hr hR,add_neg_cancel]

end
end SlabHeat3D
