import SlabHeat3D.Double148Bound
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
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Quad" => J → J → ℂ

def doubleRead148 (V : Root) (ν ε L T ξ : ℝ) (A : Quad) :=
  let μ := gibbs n M ν 1 ε
  sourceRead ν 1 ε T ξ
    (piece148 V μ (raw148 V (Matrix.of A) L T ξ) (paired148 V μ (referenceGibbs V)))

theorem doubleRead148_sum (hn : 0<n) {T : ℝ} (ht : 0≤T) (L ξ : ℝ) (A : Quad) :
    doubleRead148 U ν ε L T ξ A=
      ∑ b,collect148 (raw148 U (Matrix.of A) L T ξ) (paired148 U G H) 2 b*
        sourceRead ν 1 ε T ξ (fun x => (energyAppell U G b x:ℂ)) := by
  let X := collect148 (raw148 U (Matrix.of A) L T ξ) (paired148 U G H) 2
  have e : energyAppellTensor U G X=∑ b,X b • (fun x => (energyAppell U G b x:ℂ)) := by
    funext x
    simp only [energyAppellTensor,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change sourceRead ν 1 ε T ξ (energyAppellTensor U G X)=_
  rw [e]
  exact (oscillatory_reads (M:=M) p a hn ht ξ (k:=2)).sum _ _
    (fun b => energy_appell_subset_poly U G b univ (by simp))

theorem doubleRead148_bound (hn : 0<n) {B d L : ℝ} (hb : 0≤B) (l : 0≤L) (u : L≤B*n)
    {A : Quad} (k : 0≤d) (h : PairBound A d) (ξ : ℝ) :
    ‖doubleRead148 U ν ε L (B*n) ξ A‖≤
      Real.sqrt B*(Real.sqrt (returnGramCost ν*2)*(doubleCost148 ν d*((B*n-L)*ε^4))) := by
  have m := source_read_bound (M:=M) p zero_le_one a hn ξ (l.trans u)
    (temperate_complex_mem p zero_le_one a (energy_tensor_growth U G
      (collect148 (raw148 U (Matrix.of A) L (B*n) ξ) (paired148 U G H) 2)))
  have q : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  exact m.trans (mul_le_mul q (r17_double148 p a s (A:=Matrix.of A) k h l u ξ).2
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end SlabHeat3D.EulerSum
