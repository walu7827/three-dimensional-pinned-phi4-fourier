import SlabHeat3D.PhysicalImageFields
import SlabHeat3D.ContinuousImages
import SlabHeat3D.BallisticImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

/-- Each summand is a continuous three-angle integral. The finite
number of indices is independent of both dimensions at fixed J and H. -/
def siteImages (i j : Site n M) (J H : ℕ) (t : ℝ) :=
  let x := i.2-j.2
  ∑ v ∈ nearImages H,∑ u ∈ nearImages H,∑ b : WaveIndex J,
    continuousImage (physicalWave hν hε hs i j t b) (imageIndex x.1 u) (imageIndex x.2 v)

/-- Uniform exponentially small cost of discarding distant transverse
images in the full physical angular expression, with t measured against M. -/
theorem physical_image_error {ν T : ℝ} (hν : 0<ν) (tp : 0≤T) (J : ℕ) :
    ∃ (E D C : ℝ) (H : ℕ),0<E ∧ 3*E<ν^4 ∧ 0<D ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤T*M →
      let z := angularSiteMain hν hε hs i j J t-siteImages hν hε hs i j J H t
      ‖z‖≤D*Real.exp (-(M:ℝ)) ∧ (1+t)^((7:ℝ)/6)*‖z‖≤C := by
  obtain ⟨E,r,L,ep,sm,rp,lp,fields⟩ := physical_box_fields hν
  have kp := wave_mass_nonneg J lp rp
  obtain ⟨H,D,C,dp,cp,win⟩ := ballistic_image_window rp kp tp
  refine ⟨E,D,C,H,ep,sm,dp,cp,?_⟩
  intro n M inst ε hε he hs i j t ht hw
  have f := fields n M ε hε he hs i j J t ht
  have data : BoxData r (waveMass J L r*Real.exp ((1+1/r)*t)) (physicalField hν hε hs i j J t) := by
    rw [waveMass,sum_mul]
    exact box_data_sum univ _ f
  have e := integrated_image_error rp (mul_nonneg kp (Real.exp_pos _).le) (i.2-j.2) H data
  have eq : imageReading (i.2-j.2) H (physicalField hν hε hs i j J t)=siteImages hν hε hs i j J H t :=
    finite_continuous_images _ _ univ _ (fun b => (f b).cont)
  rw [eq,←physical_grid_reading] at e
  exact win M t ht hw _ e

/-- R4 (26) now needs dispersion only for a fixed finite number of
continuous images. The crossing window requires only n ≤ A M here. -/
theorem weighted_hartree_images {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧ ∃ J H N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-siteImages hν hε hs i j J H t‖≤C := by
  obtain ⟨E,C,ep,sm,cp,J,N,jp,old⟩ := weighted_hartree_path_error hν hb
  obtain ⟨F,_,K,H,fp,_,_,kp,images⟩ := physical_image_error hν (mul_nonneg hb ha) J
  refine ⟨min E F,C+K,lt_min ep fp,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)) sm,add_pos cp kp,J,H,N,jp,?_⟩
  intro n M inst hn aspect ε hε he hs i j t ht hw hg U
  have tm : t≤B*A*M := by rw [mul_assoc]; exact hw.trans (mul_le_mul_of_nonneg_left aspect hb)
  have e := old n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw
  have g := (images n M ε hε (he.trans (min_le_right ..)) hs i j t ht tm).2
  rw [←angular_site_main_eq] at e
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (angularSiteMain hν hε hs i j J t) _) (by positivity : 0≤(1+t)^((7:ℝ)/6))).trans
  rw [mul_add]
  exact add_le_add e g

end
end SlabHeat3D
