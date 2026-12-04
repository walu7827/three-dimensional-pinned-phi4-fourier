import SlabHeat3D.FreeBoundaryStrip
import SlabHeat3D.BoundaryMassMoment
import SlabHeat3D.WeightedReflectionB
namespace SlabHeat3D
open Complex
noncomputable section
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)

def slabBulkMass (n M : ℕ) [NeZero M] (k : Face M) := normalBackground ν ε (periodicHartreeValue hν hg hε n M hs) k
def slabTransfer (n M : ℕ) [NeZero M] (k : Face M) (z : ℂ) :=
  leftTransfer (normalCoefficient ν ε (cutoffLayers n M hν hg hε hs (n/5)) k z) (1-z)
def slabFaceA (n M : ℕ) [NeZero M] (k : Face M) (z ρ : ℂ) := reflectionA ρ (slabTransfer hν hε hs n M k z) (n/5+1)
def slabFaceB (n M : ℕ) [NeZero M] (k : Face M) (z ρ : ℂ) := reflectionB ρ (slabTransfer hν hε hs n M k z) (n/5+1)
def slabRoundTrip (n M : ℕ) [NeZero M] (k : Face M) (z ρ : ℂ) :=
  (slabFaceB hν hε hs n M k z ρ/slabFaceA hν hε hs n M k z ρ)^2*ρ^(2*n)

/-- Uniform one-face denominator on the actual two-sided strip with small
coupling chosen before the slab sizes, keeping its pinning fixed. -/
theorem physical_face_scattering_strip {ν : ℝ} (hν : 0<ν) :
    ∃ η E δ C : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<δ ∧ 0<C ∧
      ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (z ρ : ℂ), |z.re|≤η → ρ≠0 → ‖ρ‖≤1 → bulkRelation (slabBulkMass hν hε hs n M k) z ρ →
      let A := slabFaceA hν hε hs n M k z ρ
      let B := slabFaceB hν hε hs n M k z ρ
      δ≤‖A‖ ∧ ‖A‖≤C ∧ ‖ρ^(2*(n/5))*B‖≤C ∧ ‖A-(1-(1-z)*ρ)‖≤C*ε := by
  let e := ν^4/6
  have ep : 0<e := by dsimp [e]; positivity
  have sm : 3*e<ν^4 := by dsimp only [e]; linarith only [show 0<ν^4 by positivity]
  obtain ⟨H,hH,mass⟩ := physical_weighted_layer_mass hν sm
  let D := ν^2+3*e*(1/ν^2)+8
  have dm : ν^2≤D := by dsimp only [D]; linarith only [show 0≤3*e*(1/ν^2) by positivity]
  obtain ⟨η,heta,d,hd,free⟩ := uniform_free_boundary_strip (sq_pos_of_pos hν) dm
  let K := 1+Real.sqrt (4+D)
  let T := 2*(1+K)
  have kp : 0<K := by dsimp only [K]; positivity
  have tp : 0<T := by dsimp only [T]; positivity
  let E := min e (min ((1/2)/H) ((d/2)/(T*H)))
  have epos : 0<E := lt_min ep (lt_min (div_pos (by norm_num) hH) (div_pos (by positivity) (mul_pos tp hH)))
  have em : E≤e := min_le_left _ _
  refine ⟨η,E,d/2,T+T*H,heta,epos,lt_of_le_of_lt (by linarith only [em]) sm,by positivity,by positivity,?_⟩
  intro n M inst ε hε hE hs k z ρ strip hz hr rel A B
  let V := openLayerContrast hν hε hs n M
  let R := n/5
  let a := normalCoefficient ν ε (cutoffLayers n M hν hg hε hs R) k z
  have di := physical_background_interval (n:=n) hν hε (hE.trans em) hs k
  have bk : ‖(1-z)*ρ‖≤K := bulk_boundary_factor_bound ((sq_nonneg ν).trans di.1) di.2 hz hr rel
  have f := free _ di.1 di.2 z ρ strip hz hr rel
  have wm : weightedLayerMass V (R+1)≤H*ε := mass n M ε hε (hE.trans em)
  have hi : ε≤(1/2)/H := hE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc : ε≤(d/2)/(T*H) := hE.trans ((min_le_right _ _).trans (min_le_right _ _))
  have msmall : weightedLayerMass V (R+1)≤1/2 := wm.trans (by linarith only [(le_div_iff₀ hH).mp hi,mul_comm ε H])
  have diff (r : ℕ) (h : r≤R) : a r-(ρ+ρ⁻¹)=V r := physical_left_coefficient_difference hν hε hs k z ρ rel h
  obtain ⟨w,er⟩ := small_layer_transfer a (1-z) ρ hz hr R V diff bk msmall
  have err : ‖A-(1-(1-z)*ρ)‖≤T*weightedLayerMass V (R+1) := er _ le_rfl
  have be : ‖ρ^(2*R)*(B-((1-z)*ρ-ρ^2))‖≤T*weightedLayerMass V (R+1) :=
    weighted_reflection_B_error a (1-z) ρ hz hr R V diff T (fun r h => w r (by omega))
  have eSmall := err.trans (mul_le_mul_of_nonneg_left wm tp.le)
  have dd : ‖A-(1-(1-z)*ρ)‖≤d/2 := by nlinarith only [eSmall,(le_div_iff₀ (mul_pos tp hH)).mp hc]
  have half : T*weightedLayerMass V (R+1)≤T/2 := by nlinarith only [mul_le_mul_of_nonneg_left msmall tp.le]
  have au : ‖A‖≤T := by
    apply (norm_le_norm_sub_add A (1-(1-z)*ρ)).trans
    have x := (norm_sub_le 1 ((1-z)*ρ)).trans (add_le_add le_rfl bk)
    rw [norm_one] at x; dsimp only [T] at half ⊢; linarith only [err,half,x]
  have bu : ‖ρ^(2*R)*B‖≤T := by
    let y := (1-z)*ρ-ρ^2
    have ye : ‖y‖≤K+1 := (norm_sub_le _ _).trans (add_le_add bk (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr))
    have bound : ‖ρ^(2*R)*y‖≤K+1 := by
      rw [norm_mul,norm_pow]; exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg ρ) hr) (norm_nonneg y)).trans (by simpa using ye)
    have tr := norm_le_norm_sub_add (ρ^(2*R)*B) (ρ^(2*R)*y)
    rw [←mul_sub] at tr; dsimp only [T] at half ⊢; linarith only [tr,be,half,bound]
  have dA := norm_sub_norm_le (1-(1-z)*ρ) A
  rw [norm_sub_rev (1-(1-z)*ρ) A] at dA
  have tH := mul_nonneg tp.le hH.le
  exact ⟨by linarith only [dA,dd,f],by linarith only [au,tH],by linarith only [bu,tH],
    by nlinarith only [eSmall,mul_nonneg tp.le hε]⟩

end
end SlabHeat3D
