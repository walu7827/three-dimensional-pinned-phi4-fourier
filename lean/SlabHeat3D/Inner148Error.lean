import SlabHeat3D.Inner148Change
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Rows" => S → J → ℂ

def innerError148 (ν B K : ℝ) :=
  Real.sqrt B*(Real.sqrt (slotGram148 ν 2*2)*((Fintype.card (LegPair 4):ℝ)*traceCost148 ν K))

include p in
theorem innerError148_nonneg (B K : ℝ) : 0 ≤ innerError148 ν B K := by
  have := diffCost148_nonneg p
  unfold innerError148 traceCost148
  positivity

/-- Changing back to harmonic Wick costs one further covariance
difference. The constant block pairs to zero even before the limit. -/
theorem innerRead148_error (hn : 0<n) {B K : ℝ} (hb : 0≤B) (k : 0≤K)
    {Y : Rows} (h : ReturnFrame Y K) (ξ : ℝ) :
    ‖sourceRead ν 1 ε (B*n) ξ (energyAppellTensor U G (triple148 U Y))-
      sourceRead ν 1 ε (B*n) ξ (energyAppellTensor U H (triple148 U Y))‖≤
      innerError148 ν B K*ε^2 := by
  let X := traceSum148 (diff148 U G H) (triple148 U Y)
  have v := Real.sqrt_pos.mpr (slab_volume_pos (n:=n) (M:=M))
  have e : layerSize X≤(Fintype.card (LegPair 4):ℝ)*(traceCost148 ν K*ε^2) := by
    rw [layerSize,div_le_iff₀ v,mul_assoc,←card_univ]
    unfold X traceSum148
    rw [show (∑ b,traceInner148 (diff148 U G H) (triple148 U Y) b)=
      (fun y => ∑ b,traceInner148 (diff148 U G H) (triple148 U Y) b y) by
        funext y; rw [Finset.sum_apply] ]
    exact coeff_sum _ _ _ fun b _ => (div_le_iff₀ v).mp (traceInner148_size p a s k h b)
  have t : 0≤B*n := by positivity
  rw [innerRead148_change p a s hn t,sub_right_comm,sub_self,zero_sub,norm_neg]
  have m := source_read_bound (M:=M) p zero_le_one a hn ξ t
    (temperate_complex_mem p zero_le_one a (energy_tensor_growth U G X))
  have q : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  have w := Real.sqrt_le_sqrt (slotPower148 p a s X)
  have j : 0≤slotGram148 ν 2 := (Real.exp_pos _).le
  rw [show ((2:ℕ).factorial:ℝ)=2 by norm_num [Nat.factorial],←mul_assoc,
    Real.sqrt_mul (by positivity : 0≤slotGram148 ν 2*2),Real.sqrt_sq (layer_size_nonneg _)] at w
  refine m.trans ((mul_le_mul q (w.trans (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  unfold innerError148
  ring

end
end SlabHeat3D.EulerSum
