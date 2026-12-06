import SlabHeat3D.Near196Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "V" => slabVolume n M
local notation "Mat" => Matrix I I ℝ

local notation "P" => Equiv.Perm (Fin (k+3))
local notation "Y" => ComplexSlots J (k+3)

def markMap196 (B : Mat) (e : LegPair (k+3)) : Y →ₗ[ℂ] Y where
  toFun := marked196 B e
  map_add' x y := by
    funext v
    simp only [marked196,twoLegAction,driftLeg,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext v
    simp only [marked196,twoLegAction,driftLeg,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm _ c,mul_sum]

def permMap196 (σ : P) : Y →ₗ[ℂ] Y where
  toFun K := K ∘ slotPerm σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def term196 (B η : ℝ) (σ : P) (e : LegPair (k+3)) (K : Y) :=
  bracket196 p a s B η (marked196 U e (K ∘ slotPerm σ))

def markCost196 (ν B : ℝ) (k : ℕ) := readCost196 B (k+3)*(1+1/ν)^2

theorem mark_cost_pos196 (ν B : ℝ) (k : ℕ) : 0≤markCost196 ν B k :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)

variable {B η : ℝ} {f : ComplexSlots (SlabCoord (Site n M)) (k+3) →ₗ[ℂ] ℂ}
    (hf : ∀ K,bracket196 p a s B η K=f K ∧ ‖f K‖≤readCost196 B (k+3)*layerSize K)

include hf in
theorem term_bound196 (σ : P) (e : LegPair (k+3)) (K : Y) :
    ‖term196 p a s B η σ e K‖≤markCost196 ν B k*
      (cLength (sameSiteRead U⁻¹ e true false (K ∘ slotPerm σ))/Real.sqrt V+
       cLength (sameSiteRead U⁻¹ e false true (K ∘ slotPerm σ))/Real.sqrt V) := by
  rw [term196,(hf _).1,markCost196,mul_assoc,←add_div,←mul_div_assoc]
  refine (hf _).2.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (two_leg_read_bound p zero_le_one a s e _).trans ?_
  rw [selected_site_identity p zero_le_one a s,show ∀ x y : ((Fin (k+1) → J) × I → ℂ),-x-y= -(x+y) by intros; abel]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show ∀ x : ((Fin (k+1) → J) × I → ℂ),cLength (-x)=cLength x from fun x => by simp [cLength,cMass] ]
  exact coeff_add
    (sameSiteRead U⁻¹ e true false (K ∘ slotPerm σ))
    (sameSiteRead U⁻¹ e false true (K ∘ slotPerm σ))

include hf in
theorem instant_bound196 (σ : P) (e : LegPair (k+3)) (K : Y) {t : ℝ} (ht : 0≤t) :
    ‖term196 p a s B η σ e (propagateSlots U t K)‖≤
      markCost196 ν B k*(2*(readingScale ν^2*layerSize K)) := by
  refine (term_bound196 p a s hf σ e _).trans
    (mul_le_mul_of_nonneg_left ?_ (mark_cost_pos196 _ _ _))
  let Y₀ := propagateSlots U t K ∘ slotPerm σ
  have sz : layerSize Y₀≤layerSize K := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    exact ((slotPerm σ).sum_comp (fun v => ‖propagateSlots U t K v‖^2)).trans_le
      (propagate_contract p zero_le_one a s ht K)
  have t₀ := (pair196 p a s Y₀).trans (mul_le_mul_of_nonneg_left sz (sq_nonneg _))
  rw [two_mul]
  exact add_le_add ((same_site_le _ _ e true false).trans t₀)
    ((same_site_le _ _ e false true).trans t₀)

end
end SlabHeat3D.EulerSum
