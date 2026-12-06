import SlabHeat3D.HartreeImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

abbrev AngleTripleFn := ℂ → ℂ → ℂ → ℂ

/-- The other two angles may lie anywhere in their closed strips. -/
structure TripleStrip (r K : ℝ) (f : AngleTripleFn) : Prop where
  first : ∀ x y : ℂ,|x.im|≤r → |y.im|≤r → StripData r K (fun t => f t x y)
  second : ∀ t y : ℂ,|t.im|≤r → |y.im|≤r → StripData r K (fun x => f t x y)
  third : ∀ t x : ℂ,|t.im|≤r → |x.im|≤r → StripData r K (f t x)

variable {n : ℕ}

private theorem amp_diff {θ x y : ℂ → ℂ} {z : ℂ} (ht : DifferentiableAt ℂ θ z)
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z)
    (V : ℕ → ℂ) (m s : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (h : regularWave V n m s (θ z) (x z) (y z)) :
    DifferentiableAt ℂ (fun u => angularAmplitude V m s i j p a c (θ u) (x u) (y u)) z := by
  let w := fun u => angleEnergy m (θ u) (x u) (y u)
  have wc : DifferentiableAt ℂ w z := by unfold w angleEnergy; fun_prop
  have bc : DifferentiableAt ℂ (fun u => signedBath s (w u)) z :=
    (differentiableAt_const _).sub (((differentiableAt_const _).mul (wc.cpow_const h.1)).mul (differentiableAt_const _))
  have qc : DifferentiableAt ℂ (fun u => Complex.exp (θ u*I)) z := by fun_prop
  exact (differentiableAt_path V bc qc (Complex.exp_ne_zero _) i j p a c h.2).div
    ((differentiableAt_const _).mul wc) (mul_ne_zero two_ne_zero (slitPlane_ne_zero h.1))

private theorem strip_from_region (V : ℕ → ℂ) (m s r K : ℝ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (reg : ∀ θ x y : ℂ,|θ.im|≤r → |x.im|≤r → |y.im|≤r →
      regularWave V n m s θ x y ∧ ‖angularAmplitude V m s i j p a c θ x y‖≤K) :
    TripleStrip r K (angularAmplitude V m s i j p a c) := by
  have per := angular_amplitude_periods V m s i j p a c
  constructor
  · intro x y hx hy
    exact ⟨fun t => (per t x y).1,
      fun t ht => amp_diff (θ:=id) (x:=fun _ => x) (y:=fun _ => y) differentiableAt_id
        (differentiableAt_const _) (differentiableAt_const _) V m s i j p a c (reg t x y ht hx hy).1,
      fun t ht => (reg t x y ht hx hy).2⟩
  · intro t y ht hy
    exact ⟨fun x => (per t x y).2.1,
      fun x hx => amp_diff (θ:=fun _ => t) (x:=id) (y:=fun _ => y) (differentiableAt_const _)
        differentiableAt_id (differentiableAt_const _) V m s i j p a c (reg t x y ht hx hy).1,
      fun x hx => (reg t x y ht hx hy).2⟩
  · intro t x ht hx
    exact ⟨fun y => (per t x y).2.2,
      fun y hy => amp_diff (θ:=fun _ => t) (x:=fun _ => x) (y:=id) (differentiableAt_const _)
        (differentiableAt_const _) differentiableAt_id V m s i j p a c (reg t x y ht hx hy).1,
      fun y hy => (reg t x y ht hx hy).2⟩

theorem physical_amplitude_strip {ν : ℝ} (hν : 0<ν) :
    ∃ E r L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<r ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (s : ℝ),‖s‖=1 → ∀ (i j : Fin (n+1)) (p : ℕ) (a c : Bool),
      TripleStrip r (pathBound L r p) (angularAmplitude (cutMassContrast hν hε hs n M)
        (physicalMassSq hν hε hs n M) s i j p a c) := by
  obtain ⟨Q,hq,ann⟩ := uniform_annular_paths hν
  obtain ⟨r,rp,tube⟩ := uniform_angular_tube (D:=2*ν^2) (sq_pos_of_pos hν) hq
  obtain ⟨E,L,ep,sm,lp,bound⟩ := ann (1/r) r (by positivity) rp
  refine ⟨E,r,L,ep,sm,rp,lp,?_⟩
  intro n M inst ε hε he hs s sign i j p a c
  apply strip_from_region
  intro θ x y ht hx hy
  let m := physicalMassSq hν hε hs n M
  let u := anglePoint θ.re x.re y.re
  let h : ThreeAngles := (θ.im*I,x.im*I,y.im*I)
  have hh : ‖h‖≤r := by
    simp only [h,norm_prod_le_iff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact ⟨ht,hx,hy⟩
  have ew : shiftedEnergy m u h=angleEnergy m θ x y := by
    simp only [u,h,shiftedEnergy,anglePoint,angleEnergy,shifted_pair_cos,Complex.re_add_im]
  have eq : shiftedRoot u h=Complex.exp (θ*I) := by
    simp only [u,h,shiftedRoot,anglePoint,←Complex.exp_add,←add_mul,Complex.re_add_im]
  have spec := tube m (physical_mass_range hν hε hs n M) s sign u (angle_point_unit ..) h hh
  simp only [ew,eq] at spec
  obtain ⟨sp,wn,nz,hi,lo,bk,g⟩ := spec
  obtain ⟨gap,est⟩ := bound n M ε hε he hs _ _ nz hi lo bk g
  refine ⟨⟨sp,norm_pos_iff.mp ((half_pos rp).trans_le gap)⟩,?_⟩
  simp only [angularAmplitude,norm_div,norm_mul,Complex.norm_ofNat,pathBound]
  exact div_le_div₀ (by positivity) (est i j p a c) (by positivity)
    (mul_le_mul_of_nonneg_left wn (by norm_num))

end
end SlabHeat3D
