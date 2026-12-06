import SlabHeat3D.Cut148Split
import SlabHeat3D.Cut148Rows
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
local notation "Mat" => Matrix J J ℂ

local notation "Ph" => Phase n M
local notation "Six" => Fin 6 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def two148 (V : Root) (μ : Measure Ph) (x : Ph) (b c : J) : ℂ :=
  energyAppell V μ ![b,c] x

def weight148 (V : Root) (μ : Measure Ph) (x : Ph) (j : Fin 3) (u : Six) : ℂ :=
  (energyAppell V μ (u ∘ kept148 j) x:ℂ)*
    (jointCumulant μ (fun i y => energyChart V y (u (block148 j i))) univ:ℂ)

theorem probe148_one (V : Root) (μ : Measure Ph) [IsProbabilityMeasure μ]
    (x : Ph) (u : Six) :
    probe148 V μ (connected148 V μ 1) 2 x u=∑ j,weight148 V μ x j u := by
  let F := fun i y => energyChart V y (u i)
  let f := fun b => appellCoefficient μ F b x*jointCumulant μ F (Finset.univ \ b)
  have e : probe148 V μ (connected148 V μ 1) 2 x u=
      ((∑ b ∈ (powersetCard 2 univ).filter (fun b => count148 (Finset.univ \ b)=1),f b:ℝ):ℂ) := by
    rw [sum_filter]
    simp only [probe148,connected148,f,F,mul_ite,mul_zero]
  rw [e,kept148_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [kept148_complement,appell_map,joint_cumulant_map _ _ _ Finset.univ_nonempty,Complex.ofReal_mul]
  rfl

theorem weight148_layout (V : Root) (μ : Measure Ph) (x : Ph) (j : Fin 3)
    (z : Fin 3 → J) (b c d : J) :
    weight148 V μ x j (layout148 J j (z,b,c,d))=
      two148 V μ x c d*(jointCumulant μ (fun i y =>
        energyChart V y (slotCons b z i)) univ:ℂ) := by
  let u := layout148 J j (z,b,c,d)
  have e : u ∘ kept148 j= ![c,d] := by
    funext i
    fin_cases j <;> fin_cases i <;> rfl
  have f : u ∘ block148 j=slotCons b z := by
    funext i
    fin_cases j <;> fin_cases i <;> rfl
  change (energyAppell V μ (u ∘ kept148 j) x:ℂ)*
    (jointCumulant μ (fun i y => energyChart V y ((u ∘ block148 j) i)) univ:ℂ)=_
  rw [e,f]
  rfl

theorem unaverage148 (A : Mat) (L T ξ : ℝ) {k : ℕ} (h : k=2 ∨ k=4) :
    energyAppellTensor U G (collect148 (cut148 U A L T ξ) (inside148 U G H) k)=
      energyAppellTensor U G (collect148 (raw148 U A L T ξ) (inside148 U G H) k) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  funext x
  rw [collect148_test,collect148_test]
  exact test148_cut U A L T ξ _ (probe148_perm p a s h x)

end
end SlabHeat3D.EulerSum
