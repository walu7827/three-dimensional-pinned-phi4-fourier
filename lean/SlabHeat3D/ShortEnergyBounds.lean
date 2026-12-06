import SlabHeat3D.ShortEnergy
import SlabHeat3D.ShortCovariance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
structure ShortBounds (H : Root) (a b : ℝ) : Prop where
  positive : H.PosDef
  lower : ∀ x,legMass x≤a*shortEnergy H x
  upper : ∀ x,shortEnergy H x≤b^2*legMass x

theorem short_energy_dot (H : Root) (x : J → ℝ) :
    shortEnergy H x=x ⬝ᵥ (shortChart H *ᵥ x) := by
  simp only [shortEnergy,dotProduct,Fintype.sum_sum_type,short_chart_q,short_chart_p]

private theorem lower_bound (H : Root)
    (h : ∀ q,ν^2*legMass q≤q ⬝ᵥ (H *ᵥ q)) (hp : 0<ν) (x : J → ℝ) :
    legMass x≤L*shortEnergy H x := by
  let q := fun i => x (.inl i)
  let p := fun i => x (.inr i)
  have a := h q
  have b := (mul_nonneg (sq_nonneg ν) (leg_mass_nonneg q)).trans a
  have c : legMass q≤(1/ν^2)*(q ⬝ᵥ (H *ᵥ q)) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' (sq_pos_of_pos hp)]
    exact a
  have e : legMass x=legMass q+legMass p := Fintype.sum_sum_type _
  have f : p ⬝ᵥ p=legMass p := by simp [dotProduct,legMass,sq]
  rw [e]
  change _≤L*(q ⬝ᵥ (H *ᵥ q)+p ⬝ᵥ p)
  rw [f]
  linarith only [b,c,mul_nonneg (by positivity : 0≤1/ν^2) (leg_mass_nonneg p)]

private theorem chart_mass (A : RM) (x : J → ℝ) :
    cLength (complexStiffness A *ᵥ (fun i => (x i:ℂ)))=legLength (A *ᵥ x) := by
  simp only [cLength,cMass,legLength,legMass,complexStiffness,mulVec,dotProduct,
    Matrix.map_apply,Complex.ofRealHom_eq_coe,←Complex.ofReal_mul,←Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem upper_bound (W : Root) (p : W.PosDef)
    (b : ∀ z,cLength (complexChart W *ᵥ z)≤F*cLength z) (x : J → ℝ) :
    shortEnergy (W*W) x≤F^2*legMass x := by
  have ht : Wᵀ=W := by simpa only [conjTranspose_eq_transpose_of_trivial] using p.isHermitian.eq
  have t : (shortChart W)ᵀ=shortChart W := by
    ext i j
    cases i <;> cases j <;> simp [shortChart,Matrix.one_apply,eq_comm]
    exact congrArg (fun D : Root => D _ _) ht
  have e : complexChart W=complexStiffness (shortChart W) := by
    ext i j : 1
    simp [complexChart,complexStiffness,short_chart_entry]
  have d := b (fun i => (x i:ℂ))
  rw [e,chart_mass,show cLength (fun i => (x i:ℂ))=legLength x by
    simp [cLength,cMass,legLength,legMass]] at d
  have k := pow_le_pow_left₀ (show 0≤legLength _ from Real.sqrt_nonneg _) d 2
  rw [mul_pow,leg_length_sq,leg_length_sq] at k
  rw [short_energy_dot,←short_chart_mul,←mulVec_mulVec,dotProduct_mulVec,
    show x ᵥ* shortChart W=shortChart W *ᵥ x by rw [←t,vecMul_transpose,t]]
  simpa only [legMass,sq,dotProduct] using k

theorem native_short_bounds : ShortBounds K L F := by
  have p := fun i => ((physical_hartree_self_consistent (n:=n) (M:=M) hν oneSpring he hs).1 i).1.le
  refine ⟨physical_hartree_posDef hν oneSpring he p,
    lower_bound _ (physical_hartree_coercive oneSpring he p) hν,?_⟩
  rw [←physical_energy_root_square hν oneSpring he hs]
  exact upper_bound _ (physical_energy_root_posDef hν oneSpring he hs) (hartree_chart_action hν he hs)

include hν in
theorem periodic_short_bounds : ShortBounds B L F := by
  refine ⟨bare_periodic_positive hν,lower_bound _ ?_ hν,?_⟩
  · intro q
    rw [barePeriodic,torus_bilinear]
    exact (physical_hartree_coercive oneSpring le_rfl (fun _ => le_rfl) q).trans
      (le_add_of_nonneg_right (mul_nonneg zero_le_one (sum_nonneg fun _ _ => mul_self_nonneg _)))
  · rw [←bare_root_square hν]
    exact upper_bound _ (bare_root_positive hν) (bare_chart_action hν)

end
end SlabHeat3D
