import SlabHeat3D.PlaneWaves
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

private theorem complex_phase_bound {r : ℝ} (s : ℝ) (w : ℂ) (bk : ‖signedBath s w‖≤1/r)
    (L : ℕ) (θ t : ℝ) (ht : 0≤t) :
    ‖Complex.exp (I*((L:ℂ)*θ+(s:ℂ)*w^((1:ℂ)/2)*t))‖≤Real.exp ((1+1/r)*t) := by
  let z := (s:ℂ)*w^((1:ℂ)/2)*I
  have zn : ‖z‖≤1+1/r := by
    have e := norm_sub_le (1:ℂ) (signedBath s w)
    rw [signedBath,sub_sub_cancel,norm_one] at e
    exact e.trans (add_le_add le_rfl bk)
  rw [Complex.norm_exp,Real.exp_le_exp,
    show I*((L:ℂ)*θ+(s:ℂ)*w^((1:ℂ)/2)*t)=(L:ℂ)*θ*I+z*t by unfold z; ring]
  have h := mul_le_mul_of_nonneg_right ((Complex.re_le_norm z).trans zn) ht
  simpa using h

private theorem tube_coordinates (m θ : ℝ) (x y : ℂ) :
    let u := anglePoint θ x.re y.re
    let h : ThreeAngles := (0,x.im*I,y.im*I)
    shiftedEnergy m u h=angleEnergy m θ x y ∧ shiftedRoot u h=Complex.exp (θ*I) := by
  simp only [shiftedEnergy,shiftedRoot,anglePoint,angleEnergy,shifted_pair_cos,add_zero,
    Complex.re_add_im,zero_mul,Complex.exp_zero,mul_one,and_self]

/-- The physical normal angle stays real. The transverse displacements
therefore cost no exponential involving the length of the path. -/
theorem physical_wave_region {ν : ℝ} (hν : 0<ν) :
    ∃ E r L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<r ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (s : ℝ),‖s‖=1 → ∀ (θ : ℝ) (x y : ℂ),|x.im|≤r → |y.im|≤r →
      let V := cutMassContrast hν hε hs n M
      let m := physicalMassSq hν hε hs n M
      regularWave V n m s θ x y ∧
      ∀ (t : ℝ),0≤t → ∀ (i j : Fin (n+1)) (p : ℕ) (a c : Bool),
        ‖planeWave V m s t i j p a c θ x y‖≤pathBound L r p*Real.exp ((1+1/r)*t) := by
  obtain ⟨Q,hq,ann⟩ := uniform_annular_paths hν
  obtain ⟨r,rp,tube⟩ := uniform_angular_tube (D:=2*ν^2) (sq_pos_of_pos hν) hq
  obtain ⟨E,L,ep,sm,lp,bound⟩ := ann (1/r) r (by positivity) rp
  refine ⟨E,r,L,ep,sm,rp,lp,?_⟩
  intro n M inst ε hε he hs s sign θ x y hx hy V m
  let u := anglePoint θ x.re y.re
  let h : ThreeAngles := (0,x.im*I,y.im*I)
  have hh : ‖h‖≤r := by
    simp only [h,norm_prod_le_iff,norm_zero,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact ⟨rp.le,hx,hy⟩
  have spec := tube m (physical_mass_range hν hε hs n M) s sign u (angle_point_unit ..) h hh
  obtain ⟨ew,eq⟩ := tube_coordinates m θ x y
  change shiftedEnergy m u h=_ at ew
  change shiftedRoot u h=_ at eq
  simp only [ew,eq] at spec
  obtain ⟨sp,wn,nz,hi,lo,bk,g⟩ := spec
  obtain ⟨gap,est⟩ := bound n M ε hε he hs _ _ nz hi lo bk g
  refine ⟨⟨sp,norm_pos_iff.mp ((half_pos rp).trans_le gap)⟩,?_⟩
  intro t ht i j p a c
  have amp : ‖angularAmplitude V m s i j p a c θ x y‖≤pathBound L r p := by
    change ‖pathAmplitude V (signedBath s (angleEnergy m θ x y)) (Complex.exp (θ*I)) i j p a c/
      (2*angleEnergy m θ x y)‖≤_
    rw [norm_div,norm_mul,Complex.norm_ofNat,pathBound]
    exact div_le_div₀ (by positivity) (est i j p a c) (by positivity)
      (mul_le_mul_of_nonneg_left wn (by norm_num))
  simp only [planeWave,norm_mul]
  rw [mul_comm]
  exact mul_le_mul amp (complex_phase_bound s _ bk _ θ t ht) (norm_nonneg _) (by unfold pathBound; positivity)

end
end SlabHeat3D
