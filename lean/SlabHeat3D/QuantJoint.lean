import SlabHeat3D.QuantTime
import SlabHeat3D.JointMirrorContour
import SlabHeat3D.PhysicalSlitInversion
import SlabHeat3D.HartreeCircleReading

/-! # Quantitative joint contour, slit and circle reconstructions (time window explicit) -/

namespace SlabHeat3D
open Complex MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem physical_hartree_joint_contour_q {ν : ℝ} (hν : 0<ν) :
    ∃ η E c K R c0 : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<K ∧ 0<R ∧ R<η ∧ 0 ≤ c0 ∧
    ∃ N : ℕ,∀ B : ℝ,0 ≤ B → ∃ D : ℝ,0<D ∧ D ≤ Real.exp (c0*(1+B)) ∧
    ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧ ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε)
    (_ : ε≤E) (hs : 3*ε<ν^4) (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    let g := fun x y => siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y
    (∀ (k : Face M) (z : ℂ),|z.re|≤η → z∈offBulkBands (slabBulkMass hν hε hs n M k) →
      DifferentiableAt ℂ (finiteModeValue hν hε hs k j.1 i.1 J) z) ∧
    (∀ x : ℝ, |x|=η → Integrable (fun y => Complex.exp (verticalPoint x y*t)*g x y)) ∧
    ‖lineIntegral (-η) t (g (-η))‖≤K*Real.exp (-η*t) ∧
    ∀ r : ℝ,0<r → r≤R →
    siteFiniteGreen hν hε hs i j 0 J+staticMirrorCircle hν hε hs i j J r t=0 ∧
    ‖(positionReading U U⁻¹ t i j:ℂ)-
      (lineIntegral (-η) t (g (-η))-lineIntegral η t (g η)-staticMirrorCircle hν hε hs i j J r t)‖
      ≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) := by
  obtain ⟨a,ap,reconstruct⟩ := physical_hartree_time_reconstruction_on_narrow_lines_q hν
  obtain ⟨b,bp,control⟩ := finite_mirror_line_integral hν
  obtain ⟨s,e₃,sp,p₃,_,hol⟩ := physical_finite_mirror_strip hν
  obtain ⟨r₀,e₄,rp,p₄,_,circle⟩ := physical_static_mirror_circle hν
  let η := min a (min b s)
  have ep : 0<η := lt_min ap (lt_min bp sp)
  obtain ⟨e₁,c,c0,p₁,sm,cp,hc0,N₁,chooseB⟩ := reconstruct η ep (min_le_left ..)
  obtain ⟨e₂,K,p₂,_,kp,N₂,both⟩ := control η ep ((min_le_right ..).trans (min_le_left ..))
  let E := min (min e₁ e₂) (min e₃ e₄)
  have Ep : 0<E := lt_min (lt_min p₁ p₂) (lt_min p₃ p₄)
  have small : 3*E<ν^4 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show E≤e₁ from (min_le_left ..).trans (min_le_left ..)) (by norm_num : (0:ℝ)≤3)) sm
  refine ⟨η,E,c,K,min r₀ (η/2),c0,ep,Ep,small,cp,kp,lt_min rp (half_pos ep),
    (min_le_right ..).trans_lt (half_lt_self ep),hc0,max N₁ N₂,fun B hb => ?_⟩
  obtain ⟨D,dp,hD,J,jp,hJ,time⟩ := chooseB B hb
  refine ⟨D,dp,hD,J,jp,hJ,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U g
  obtain ⟨ha,hb',hc,hd⟩ : ε≤e₁ ∧ ε≤e₂ ∧ ε≤e₃ ∧ ε≤e₄ := by
    simp only [E,le_min_iff] at he
    exact ⟨he.1.1,he.1.2,he.2.1,he.2.2⟩
  have lines := both n M ((le_max_right ..).trans hn) ε hε hb' hs i j J
  have left := (lines (-η) t (by rw [abs_neg,abs_of_pos ep])).2
  refine ⟨fun k z strip => hol n M ε hε hc hs k j.1 i.1 J z
    (strip.trans ((min_le_right ..).trans (min_le_right ..))),
    fun x hx => (lines x t hx).1,left,?_⟩
  intro r hr hR
  have circ := circle n M ε hε hd hs i j J t r hr (hR.trans (min_le_left ..))
  have err := time n M ((le_max_left ..).trans hn) ε hε ha hs i j t ht hw
  let X := (positionReading U U⁻¹ t i j:ℂ)
  let A := siteFiniteGreen hν hε hs i j 0 J
  let L := lineIntegral (-η) t (g (-η))
  let H := lineIntegral η t (g η)
  rw [circ,add_neg_cancel]
  refine ⟨rfl,?_⟩
  change ‖X-(L-H- -A)‖≤_
  rw [show X-(L-H- -A)=X-(A-H)-L by ring]
  exact (norm_sub_le _ _).trans (add_le_add err left)

theorem physical_hartree_slit_reconstruction_q {ν : ℝ} (hν : 0<ν) :
    ∃ η E c K c0 : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<K ∧ 0 ≤ c0 ∧
    ∃ N : ℕ,∀ B : ℝ,0 ≤ B → ∃ D : ℝ,0<D ∧ D ≤ Real.exp (c0*(1+B)) ∧
    ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧ ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε)
    (_ : ε≤E) (hs : 3*ε<ν^4) (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    Continuous (siteSlitDensity hν hε hs i j J t) ∧ Integrable (siteSlitDensity hν hε hs i j J t) ∧
    ‖(positionReading U U⁻¹ t i j:ℂ)-siteSlitReading hν hε hs i j J t‖
      ≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) := by
  obtain ⟨η,e,c,K,R,c0,hp,ep,sm,cp,kp,rp,_,hc0,N,chooseB⟩ := physical_hartree_joint_contour_q hν
  obtain ⟨e',ep',_,shift⟩ := physical_site_slit_identity hν
  refine ⟨η,min e e',c,K,c0,hp,lt_min ep ep',?_,cp,kp,hc0,N,fun B hb => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ)≤3)).trans_lt sm
  obtain ⟨D,dp,hD,J,jp,hJ,joint⟩ := chooseB B hb
  refine ⟨D,dp,hD,J,jp,hJ,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  obtain ⟨hol,inte,_,circ⟩ := joint n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw
  obtain ⟨zero,err⟩ := circ R rp le_rfl
  obtain ⟨cont,integrable,eq⟩ := shift n M ε hε (he.trans (min_le_right ..)) hs i j J η t hp ht hol inte
  refine ⟨cont,integrable,?_⟩
  have alg (a b c d : ℂ) (h : a+d=0) : a+b-c=b-c-d := by linear_combination h
  rw [eq,alg _ _ _ _ zero]
  exact err

theorem physical_hartree_circle_reconstruction_q {ν : ℝ} (hν : 0<ν) :
    ∃ η E c K c0 : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<K ∧ 0 ≤ c0 ∧
    ∃ N : ℕ,∀ B : ℝ,0 ≤ B → ∃ D : ℝ,0<D ∧ D ≤ Real.exp (c0*(1+B)) ∧
    ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧ ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε)
    (_ : ε≤E) (hs : 3*ε<ν^4) (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    (∀ k : Face M,Continuous (modeCircleDensity hν hε hs k j.1 i.1 J t)) ∧
    ‖(positionReading U U⁻¹ t i j:ℂ)-siteCircleReading hν hε hs i j J t‖
      ≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) := by
  obtain ⟨η,e,c,K,c0,hp,ep,sm,cp,kp,hc0,N,chooseB⟩ := physical_hartree_slit_reconstruction_q hν
  obtain ⟨e',ep',_,eq⟩ := physical_site_circle_identity hν
  refine ⟨η,min e e',c,K,c0,hp,lt_min ep ep',(mul_le_mul_of_nonneg_left (min_le_left ..)
    (by norm_num : (0:ℝ)≤3)).trans_lt sm,cp,kp,hc0,N,fun B hb => ?_⟩
  obtain ⟨D,dp,hD,J,jp,hJ,est⟩ := chooseB B hb
  refine ⟨D,dp,hD,J,jp,hJ,?_⟩
  intro n M inst hn ε hε he hs i j t ht hw hg U
  obtain ⟨cont,id⟩ := eq n M ε hε (he.trans (min_le_right ..)) hs i j J t
  rw [←id]
  exact ⟨cont,(est n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw).2.2⟩

end
end SlabHeat3D
