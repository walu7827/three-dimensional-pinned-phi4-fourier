import SlabHeat3D.FourPaths
import SlabHeat3D.WeightedCircleError
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped Interval
variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def pathAngularSum (V : ℕ → ℂ) (i j : Fin (n+1)) (J : ℕ) (t θ ω y : ℝ) :=
  ∑ p ∈ range J, ∑ a : Bool, ∑ c : Bool,
    Complex.exp (I*((pathLength i j p a c:ℂ)*θ+(y:ℂ)*t))*
      pathAmplitude V (1-verticalPoint 0 y) (upperRoot θ) i j p a c/(2*(ω:ℂ)^2)

theorem physical_path_angles (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ : ℝ) :
    let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
    let V := cutMassContrast hν hε hs n M
    modeCircleDensity hν hε hs k i j J t θ=
      pathAngularSum V i j J t θ ω ω+pathAngularSum V i j J t θ ω (-ω) := by
  intro ω V
  have dp : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε le_rfl hs k).1
  have one (y : ℝ) (hy : y^2=slabBulkMass hν hε hs n M k+2-2*Real.cos θ) :
      roundTripAngularSum hν hε hs k i j J t θ ω y=pathAngularSum V i j J t θ ω y := by
    obtain ⟨nz,_,rel⟩ := (rim_bulk_data hy).1
    apply sum_congr rfl; intro p _
    rw [←angular_phase,mul_assoc,physical_four_paths hν hε hs k i j p nz rel]
    simp only [mul_sum,sum_div,←mul_assoc,angular_phase,V]
  rw [physical_round_trip_angles]
  exact congrArg₂ (·+·) (one ω (band_frequency_sq dp θ)) (one (-ω) (by rw [neg_sq]; exact band_frequency_sq dp θ))

def sitePathReading (i j : Site n M) (J : ℕ) (t : ℝ) :=
  ((2*Real.pi:ℝ):ℂ)⁻¹*faceModeAverage (i.2-j.2) (fun k =>
    ∫ θ in -Real.pi..Real.pi,
      let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
      let V := cutMassContrast hν hε hs n M
      pathAngularSum V j.1 i.1 J t θ ω ω+pathAngularSum V j.1 i.1 J t θ ω (-ω))

theorem site_path_identity (i j : Site n M) (J : ℕ) (t : ℝ) :
    siteCircleReading hν hε hs i j J t=sitePathReading hν hε hs i j J t := by
  unfold siteCircleReading sitePathReading
  simp_rw [physical_path_angles]

theorem weighted_hartree_path_error {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-sitePathReading hν hε hs i j J t‖≤C := by
  obtain ⟨E,C,ep,sm,cp,J,N,jp,h⟩ := weighted_hartree_circle_error hν hb
  refine ⟨E,C,ep,sm,cp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  rw [←site_path_identity]
  exact h n M hn ε hε he hs i j t ht hw

end
end SlabHeat3D
