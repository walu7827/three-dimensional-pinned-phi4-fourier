import SlabHeat3D.ScalarLatticeKernel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

def scalarSlice (m t a b : ℝ) (z : ℂ) :=
  Complex.exp ((-(angleEnergy m z a b)^((1:ℂ)/2)*t)*I)

theorem scalar_slice_real {m : ℝ} (mp : 0<m) (t a b x : ℝ) :
    scalarSlice m t a b x=latticePhase m (-1) t (x,a,b) := by
  have e := real_energy_root mp (x,a,b)
  simp only at e
  rw [scalarSlice,e,latticePhase]; push_cast; ring_nf

/-- Only the scalar phase is shifted. The compact tube already proved for
the physical dispersion gives a uniform bound on its imaginary growth. -/
theorem scalar_strip {A D : ℝ} (ap : 0<A) :
    ∃ r : ℝ,0<r ∧ ∀ m∈Set.Icc A D,∀ t : ℝ,0≤t → ∀ a b : ℝ,
      StripData r (Real.exp ((1+1/r)*t)) (scalarSlice m t a b) := by
  obtain ⟨r,rp,tube⟩ := uniform_angular_tube (D:=D) ap (by norm_num : (1:ℝ)<2)
  refine ⟨r,rp,?_⟩
  intro m hm t ht a b
  have data (z : ℂ) (hz : |z.im|≤r) :
      angleEnergy m z a b∈slitPlane ∧ ‖signedBath 1 (angleEnergy m z a b)‖≤1/r := by
    let u := anglePoint z.re a b
    let h : ThreeAngles := (z.im*I,0,0)
    have hh : ‖h‖≤r := by
      simp only [h,norm_prod_le_iff,norm_zero,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact ⟨hz,rp.le,rp.le⟩
    have e : shiftedEnergy m u h=angleEnergy m z a b := by
      simp only [u,h,shiftedEnergy,anglePoint,angleEnergy,shifted_pair_cos,Complex.re_add_im,add_zero]
    obtain ⟨sp,_,_,_,_,bk,_⟩ := tube m hm 1 (by simp) u (angle_point_unit ..) h hh
    rw [←e]; exact ⟨sp,bk⟩
  constructor
  · intro z; simp only [scalarSlice,angleEnergy,Complex.cos_add_two_pi]
  · intro z hz
    have wc : DifferentiableAt ℂ (fun v => angleEnergy m v a b) z := by unfold angleEnergy; fun_prop
    exact ((((wc.cpow_const (c:=(1:ℂ)/2) (data z hz).1).neg).mul
      (differentiableAt_const (t:ℂ))).mul (differentiableAt_const I)).cexp
  · intro z hz
    have h := norm_sub_le (1:ℂ) (signedBath 1 (angleEnergy m z a b))
    have e := h.trans (add_le_add le_rfl (data z hz).2)
    simp only [signedBath,Complex.ofReal_one,one_mul,sub_sub_cancel,norm_mul,Complex.norm_I,
      mul_one,norm_one] at e
    rw [scalarSlice,Complex.norm_exp,Real.exp_le_exp]
    apply (re_le_norm _).trans
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right e ht

theorem harmonic_slice_decay {m t a b r : ℝ} (rp : 0<r)
    (hf : StripData r (Real.exp ((1+1/r)*t)) (scalarSlice m t a b))
    (k : ℤ) (d : ℝ) :
    ‖angleMean d (d+2*π) (fun x => harmonic k x*scalarSlice m t a b x)‖≤
      Real.exp ((1+1/r)*t-r*|(k:ℝ)|) := by
  have per : Function.Periodic (fun x : ℝ => harmonic k x*scalarSlice m t a b x) (2*π) := by
    intro x
    dsimp only [harmonic]
    push_cast
    rw [hf.periodic,mul_add,add_mul,Complex.exp_add,mul_assoc (k:ℂ) (2*π:ℂ) I,
      Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have e := mode_coefficient_decay rp hf (-k)
  rw [angleMean,per.intervalIntegral_add_eq d 0,zero_add]
  simpa only [modeCoeff,harmonic,Int.cast_neg,neg_neg,abs_neg,sub_eq_add_neg,neg_mul,
    Real.exp_add] using e

end
end SlabHeat3D
