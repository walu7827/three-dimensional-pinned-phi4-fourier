import SlabHeat3D.PhysicalModeCircle
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

/-- The entire angular integral, then the actual finite transverse
synthesis with its phase and M⁻². Angular frequency contributes 1/(2π). -/
def siteCircleReading (i j : Site n M) (J : ℕ) (t : ℝ) :=
  ((2*Real.pi:ℝ):ℂ)⁻¹*faceModeAverage (i.2-j.2) (fun k =>
    ∫ θ in -Real.pi..Real.pi,modeCircleDensity hν hε hs k j.1 i.1 J t θ)

theorem site_density_synthesis (i j : Site n M) (J : ℕ) (t y : ℝ) :
    siteSlitDensity hν hε hs i j J t y=
    faceModeAverage (i.2-j.2) (fun k => modeSlitDensity hν hε hs k j.1 i.1 J t y) := by
  let z := verticalPoint 0 y
  let w := -Complex.exp (z*t)
  let b := fun k : Face M => finiteModeBank hν hε hs k j.1 i.1 J
  change w*(faceModeAverage (i.2-j.2) (fun k => b k 1 y)-faceModeAverage (i.2-j.2) (fun k => b k (-1) y))/z=
    faceModeAverage (i.2-j.2) (fun k => w*(b k 1 y-b k (-1) y)/z)
  simp_rw [show ∀ a : ℂ,w*a/z=w/z*a by intro a; ring]
  exact (face_mode_average_linear ..).symm

theorem physical_site_circle_identity {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (J : ℕ) (t : ℝ),
      (∀ k : Face M,Continuous (modeCircleDensity hν hε hs k j.1 i.1 J t)) ∧
      siteSlitReading hν hε hs i j J t=siteCircleReading hν hε hs i j J t := by
  obtain ⟨E,ep,sm,m⟩ := physical_mode_circle_integral hν
  refine ⟨E,ep,sm,?_⟩
  intro n M inst ε hε he hs i j J t
  have h (k : Face M) := m n M ε hε he hs k j.1 i.1 J t
  refine ⟨fun k => (h k).2.1,?_⟩
  unfold siteSlitReading siteCircleReading
  simp_rw [site_density_synthesis,faceModeAverage]
  rw [integral_div,integral_finset_sum _ (fun k _ => ((h k).1.const_mul (faceCharacter k (i.2-j.2))))]
  simp_rw [integral_const_mul,show ∀ k : Face M,(∫ y : ℝ,modeSlitDensity hν hε hs k j.1 i.1 J t y)=
    ∫ θ in -Real.pi..Real.pi,modeCircleDensity hν hε hs k j.1 i.1 J t θ from fun k => (h k).2.2]

/-- Physical approximation with the two signs and all transverse modes,
without any contour, root selection or boundary-limit hypotheses. -/
theorem physical_hartree_circle_reconstruction {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E c D K : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<D ∧ 0<K ∧
    ∃ J N : ℕ,0<J ∧ ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε)
    (_ : ε≤E) (hs : 3*ε<ν^4) (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    (∀ k : Face M,Continuous (modeCircleDensity hν hε hs k j.1 i.1 J t)) ∧
    ‖(positionReading U U⁻¹ t i j:ℂ)-siteCircleReading hν hε hs i j J t‖
      ≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) := by
  obtain ⟨η,e,c,D,K,hp,ep,sm,cp,dp,kp,J,N,jp,est⟩ := physical_hartree_slit_reconstruction hν hb
  obtain ⟨e',ep',_,eq⟩ := physical_site_circle_identity hν
  refine ⟨η,min e e',c,D,K,hp,lt_min ep ep',(mul_le_mul_of_nonneg_left (min_le_left ..)
    (by norm_num : (0:ℝ)≤3)).trans_lt sm,cp,dp,kp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  obtain ⟨cont,id⟩ := eq n M ε hε (he.trans (min_le_right ..)) hs i j J t
  rw [←id]
  exact ⟨cont,(est n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw).2.2⟩

end
end SlabHeat3D
