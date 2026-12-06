import SlabHeat3D.AngularBankPair
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem continuous_upper_root : Continuous upperRoot := by
  have e : upperRoot=fun θ => (Real.cos θ:ℂ)+(Real.sin θ:ℂ)*I := by
    funext θ; apply Complex.ext <;> simp [upperRoot,-Complex.ofReal_sin,-Complex.ofReal_cos]
  rw [e]; fun_prop

/-- The individual factors in the intact angular integrand are continuous
through the two grazing angles. No bound for their derivatives is used. -/
theorem continuous_physical_circle {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t : ℝ),
      Continuous (modeCircleDensity hν hε hs k i j J t) := by
  obtain ⟨σ,E,δ,C,sp,ep,sm,dp,_,face⟩ := physical_face_scattering_strip hν
  refine ⟨E,ep,sm,?_⟩
  intro n M inst ε hε he hs k i j J t
  let d := slabBulkMass hν hε hs n M k
  have pos : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  let ω := bandFrequency d
  let g := fun y ρ => finiteMirrorGreen hν hε hs n M k (verticalPoint 0 y) ρ i j J
  have wc : Continuous ω := continuous_band_frequency d
  have term (y : ℝ → ℝ) (cy : Continuous y) (sq : ∀ θ,y θ ^ 2=ω θ ^ 2) :
      Continuous (fun θ => angularTerm g t (ω θ) (y θ) θ) := by
    have pair : Continuous (fun θ => (verticalPoint 0 (y θ),upperRoot θ)) :=
      ((continuous_vertical_point 0).comp cy).prodMk continuous_upper_root
    have gc : Continuous (fun θ => g (y θ) (upperRoot θ)) := by
      apply continuous_iff_continuousAt.mpr; intro θ
      have disp := (sq θ).trans (band_frequency_sq pos θ)
      obtain ⟨nz,unit,rel⟩ := (rim_bulk_data disp).1
      have a := (face n M ε hε he hs k (verticalPoint 0 (y θ)) (upperRoot θ)
        (by simpa [verticalPoint] using sp.le) nz unit.le rel).1
      exact (continuousAt_finite_kernel_pair hν hε hs k i j J nz (norm_pos_iff.mp (dp.trans_le a))).comp
        (f:=fun θ => (verticalPoint 0 (y θ),upperRoot θ)) pair.continuousAt
    simp_rw [angularTerm,lower_minus_upper]
    have nz (θ : ℝ) : (ω θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (band_frequency_pos pos θ).ne'
    have num : Continuous (fun θ => Complex.exp (verticalPoint 0 (y θ)*t)*
        ((-2*I*(Real.sin θ:ℂ))*g (y θ) (upperRoot θ))) :=
      (((continuous_vertical_point 0).comp cy |>.mul continuous_const).cexp).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul gc)
    have den : Continuous (fun θ => 2*(ω θ:ℂ)^2) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp wc).pow 2)
    exact num.div den (fun θ => mul_ne_zero (by norm_num) (pow_ne_zero 2 (nz θ)))
  exact (term ω wc (fun _ => rfl)).add (term (fun θ => -ω θ) wc.neg (fun θ => neg_sq _))

theorem physical_mode_circle_integral {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t : ℝ),
      Integrable (modeSlitDensity hν hε hs k i j J t) ∧
      Continuous (modeCircleDensity hν hε hs k i j J t) ∧
      (∫ y : ℝ,modeSlitDensity hν hε hs k i j J t y)=
        ∫ θ in -Real.pi..Real.pi,modeCircleDensity hν hε hs k i j J t θ := by
  obtain ⟨a,ap,sm,cj⟩ := continuous_physical_mode_jump hν
  obtain ⟨b,bp,_,cc⟩ := continuous_physical_circle hν
  refine ⟨min a b,lt_min ap bp,(mul_le_mul_of_nonneg_left (min_le_left ..)
    (by norm_num : (0:ℝ)≤3)).trans_lt sm,?_⟩
  intro n M inst ε hε he hs k i j J t
  have pos := (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε he hs k).1
  have c := cc n M ε hε (he.trans (min_le_right ..)) hs k i j J t
  obtain ⟨inte,eq⟩ := fold_two_bands pos (cj n M ε hε (he.trans (min_le_left ..)) hs k i j J t)
    (mode_slit_support hν hε hs k i j J t) c (physical_angular_pair hν hε hs k i j J t)
  exact ⟨inte,c,eq⟩

end
end SlabHeat3D
