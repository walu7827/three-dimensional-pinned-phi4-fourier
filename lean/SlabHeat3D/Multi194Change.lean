import SlabHeat3D.Multi194Linearity
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {h R : ℝ}

variable {k : ℕ}
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

local notation "γ" => gibbs n M ν 1 ε
local notation "P" => tensorEntry (chartEntry U)
local notation "T" => Fin k ⊕ Fin k
local notation "Part" => Finpartition (univ : Finset T)

private theorem part_change194 (q : Part) (x y : Fin k → J) :
    (∏ b ∈ q.parts,jointCumulant γ (fun i w => energyChart U w (Sum.elim x y i)) b)=
      arraySandwich P P (fun u v => rawPart194 p a s q (Sum.elim u v) 1) x y := by
  let f := fun (z : Fin k → J) (t : Fin k → Option J) i (w : Phase n M) =>
    (t i).elim (energyChart U w (z i)) (energyChart 1 w)
  let F := fun t u => Sum.elim (f x t) (f y u)
  let Z := fun t u => ∏ b ∈ q.parts,jointCumulant γ (F t u) b
  let o := fun _ : Fin k => (none : Option J)
  let someOf := fun (z : Fin k → J) i => some (z i)
  have grow (z t i) : Function.HasTemperateGrowth (f z t i) := by
    unfold f
    cases t i with
    | none => exact (energy_chart_linear_poly U _).temperate
    | some j => exact (energy_chart_linear_poly 1 j).temperate
  have tg (t u i) : Function.HasTemperateGrowth (F t u i) := by
    cases i with
    | inl r => exact grow x t r
    | inr r => exact grow y u r
  have left : Z o o=∑ u,P x u*Z (someOf u) o := by
    apply expand_side194 p a q Function.Embedding.inl U x (fun t => F t o)
      (fun t => tg t o) (fun _ _ _ => rfl)
    intro i t u eq r ne
    cases r with
    | inl j => simp only [F,Sum.elim_inl,f,eq j (fun h => ne (congrArg Sum.inl h))]
    | inr j => rfl
  have right (t) : Z t o=∑ v,P y v*Z t (someOf v) := by
    apply expand_side194 p a q Function.Embedding.inr U y (F t) (tg t) (fun _ _ _ => rfl)
    intro i u v eq r ne
    cases r with
    | inr j => simp only [F,Sum.elim_inr,f,eq j (fun h => ne (congrArg Sum.inr h))]
    | inl j => rfl
  have e : (fun i w => energyChart U w (Sum.elim x y i))=F o o := by
    funext i; cases i <;> rfl
  rw [e]
  refine left.trans (sum_congr rfl fun u _ => ?_)
  rw [right,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h : F (someOf u) (someOf v)=(fun i w => energyChart 1 w (Sum.elim u v i)) := by
    funext i; cases i <;> rfl
  simp only [Z,h,rawPart194,rawCumulant,static_law_actual,mul_assoc]

theorem other_change194 :
    arraySandwich P P (fun (x y : Fin k → J) =>
      ∑ q ∈ others194 k k,rawPart194 p a s q (Sum.elim x y) 1)=otherGram194 U γ := by
  funext x y
  unfold otherGram194
  simp_rw [part_change194 p a s]
  simp only [arraySandwich,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro _ _
  exact sum_comm

end
end SlabHeat3D.EulerSum
