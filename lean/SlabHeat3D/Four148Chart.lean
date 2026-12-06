import SlabHeat3D.Four148Weight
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
local notation "Four" => Fin 4 → J
local notation "Rows" => Fin 4 → J → ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

/-- Expand the four labelled energy coordinates of the true cumulant.
Only the marked occurrence changes at each application of multilinearity. -/
theorem cumulant148_chart (u : Four) :
    cumulant148 U G u=∑ d : Four,(∏ i,complexChart U (u i) (d i))*cumulant148 1 G d := by
  let L := fun (t : Fin 4 → Option J) (i : Fin 4) =>
    (t i).elim (energyLeg U (u i)) (energyLeg (1 : Root))
  let F := fun t i (x : Ph) => L t i x
  let m := fun t => labelMoment G (F t)
  have ex : ExpandsSlots (fun i => chartEntry U (u i))
      (fun t => jointCumulant G (F t) univ) := by
    intro i t y h k w
    have b : SplitsLabel i (chartEntry U (u i)) (m t) (fun j => m (y j)) := by
      apply split_label_moment (F t) (fun j => F (y j)) _ _ G
        (fun j q => (physical_temperate_integrable p zero_le_one a
          (linear_label_growth (L (y j)) q)).1)
      · intro x
        simp only [F,L,h,k,Option.elim_none,Option.elim_some]
        exact energy_chart_sum U x (u i)
      · intro r hr j
        simp only [F,L,w r hr j]
    have c : SplitsLabel i (chartEntry U (u i)) (markMoment i (m t))
        (fun j => markMoment i (m (y j))) := by
      exact ⟨fun q hq => by simp only [markMoment,if_pos hq,one_mul,b.1 q hq],
        fun q hq j => by simp [markMoment,hq]⟩
    have z := (split_subset_product c (split_reciprocal_moment b)).1 univ (mem_univ i)
    simp only [marked_cumulant _ (mem_univ i)] at z
    exact z
  have e := congrArg Complex.ofReal (expand_slots _ _ ex)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod] at e
  exact e

def readFour148 (V : Root) (μ : Measure Ph) (R : Rows) :=
  ∑ u : Four,cumulant148 V μ u*∏ i,R i (u i)

def nativeFour148 (V : Root) (R : Rows) : Rows :=
  fun i => Matrix.vecMul (R i) (complexChart V)

theorem readFour148_chart (R : Rows) :
    readFour148 U G R=readFour148 1 G (nativeFour148 U R) := by
  simp only [readFour148,cumulant148_chart p a s,sum_mul,nativeFour148,Matrix.vecMul,
    dotProduct,Fintype.prod_sum,mul_sum,prod_mul_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem nativeFour148_position (l : S) :
    Matrix.vecMul (fun j => (energyPositionRow U⁻¹ l j:ℂ)) (complexChart U)=
      fun j => if j=Sum.inl l then 1 else 0 := by
  have e := short_chart_cancel _ _ (physical_energy_root_inverse (n:=n) (M:=M) p zero_le_one a s).1
  funext j
  have h := congrArg (fun X : Mat => X (.inl l) j) e
  dsimp only at h
  simp only [Matrix.mul_apply,Matrix.one_apply,show (Sum.inl l : J)=j ↔ j=Sum.inl l from eq_comm] at h
  change (∑ i,(energyPositionRow U⁻¹ l i:ℂ)*complexChart U i j)=_
  rw [←h]
  refine sum_congr rfl fun i _ => ?_
  cases i <;> simp [energyPositionRow,complexChart,chartEntry]

end
end SlabHeat3D.EulerSum
