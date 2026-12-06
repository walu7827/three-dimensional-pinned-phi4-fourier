import SlabHeat3D.Pair194Slice
import SlabHeat3D.Pair194Single
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J k
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "γ" => gibbs n M ν 1 ε

local notation "Δ" => cov194 U γ-1
local notation "Y" => ComplexSlots J (k+1)
local notation "D₀" => star194 U ν ε
local notation "r₀" => forceGapCost ν*ε^2

theorem gram_edge194 (sm : r₀≤1) {K : X} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    cLength (pairAction194 U γ K-K-(ε:ℂ)^2 • (∑ h,leg194 D₀ h K))≤
      3^k*r₀^2*cLength K := by
  rw [full194 p a s hk,smul_sum]
  have b := (multi_edge194 (gap_norm194 p a s) sm univ K).2
  simp only [scaled_leg194 p a s,card_univ,Fintype.card_fin] at b
  exact b

/-- Subtract the Gram term on the harmonic drift from the differentiated
pairings. Restoring the missing leg cancels every term off that leg.
After the single replacement, the remainder has at least two edges. -/
theorem cancel194 {K : Y} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    (∑ h,slicedPair194 U γ h K)-pairAction194 U γ (harmonicAction U K)-
      (ε:ℂ)^2 • massShift194 D₀ U K=
    -∑ h,leg194 Δ h (partial194 Δ (univ.erase h) (driftLeg U h K)-driftLeg U h K) := by
  rw [full194 p a s (harmonic_action_symmetric U hk),sum_drift194,massShift194,smul_neg,
    smul_sum,←sum_sub_distrib,sub_neg_eq_add,←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro h _
  have e := insert194 Δ (notMem_erase h univ) (driftLeg U h K)
  rw [insert_erase (mem_univ h)] at e
  rw [omitted194 p a s h hk,e,diff_leg194,←compose194,←scaled_leg194 p a s]
  abel

theorem shift_error194 (sm : r₀≤1) {K : Y} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    cLength ((∑ h,slicedPair194 U γ h K)-pairAction194 U γ (harmonicAction U K)-
      (ε:ℂ)^2 • massShift194 D₀ U K)≤
        ((k+1:ℕ):ℝ)*(3^k*r₀^2*(driftCost ν 1*cLength K)) := by
  have hd := gap_norm194 (n:=n) (M:=M) p a s
  have rp := (norm_nonneg _).trans hd
  rw [cancel194 p a s hk,coeff_length,WithLp.toLp_neg,norm_neg,←coeff_length]
  let E := fun h => partial194 Δ (univ.erase h) (driftLeg U h K)-driftLeg U h K
  have each (h : Fin (k+1)) :
      cLength (leg194 Δ h (E h))≤3^k*r₀^2*(driftCost ν 1*cLength K) := by
    have t := (multi_edge194 hd sm (univ.erase h) (driftLeg U h K)).1
    rw [card_erase_of_mem (mem_univ h),card_univ,Fintype.card_fin,Nat.add_sub_cancel] at t
    refine (coeff_of_square (x:=leg194 Δ h (E h)) (y:=E h) (norm_nonneg _)
      (leg_mass194 Δ h (E h))).trans ?_
    refine (mul_le_mul hd t (coeff_nonneg _) rp).trans ?_
    have b := drift_leg_length p zero_le_one a s h hk
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (show 0≤(3:ℝ)^k*r₀^2 by positivity))
    exact le_of_eq (by ring)
  have b := coeff_sum univ (fun h => leg194 Δ h (E h)) _ (fun h _ => each h)
  rw [card_univ,Fintype.card_fin] at b
  rw [show (∑ h,leg194 Δ h (E h))=(fun t => ∑ h,leg194 Δ h (E h) t) by
    funext t; rw [Finset.sum_apply]]
  exact b

end
end SlabHeat3D.EulerSum
