import SlabHeat3D.Mixed44Six
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U

theorem variance44_cancel {k : ℕ} (b c : Fin k → J) :
    (∑ d,tensorEntry (chartEntry U⁻¹) b d*tensorEntry (chartEntry U) d c)=
      if b=c then 1 else 0 := by
  have e (i j : J) : (∑ r,chartEntry U⁻¹ i r*chartEntry U r j)=if i=j then 1 else 0 := by
    have q := short_chart_mul U⁻¹ U
    rw [(physical_energy_root_inverse p zero_le_one a s).1,short_chart_one] at q
    have h := congrArg (fun A => A i j) q
    simpa only [Matrix.mul_apply,short_chart_entry,Matrix.one_apply] using h
  trans ∏ i,∑ r,chartEntry U⁻¹ (b i) r*chartEntry U r (c i)
  · rw [Fintype.prod_sum]
    simp only [tensorEntry,prod_mul_distrib]
  simp_rw [e]
  rw [Fintype.prod_ite_zero,prod_const_one]
  by_cases h : b=c
  · simp [h]
  · simp [h,show ¬∀ i,b i=c i from fun e => h (funext e)]

/-- Undo the inverse chart on all four ordered legs of the actual long
interval. The Wick subtraction still uses the reference law. -/
theorem variance44_chart (A : J → J → ℂ) {L T : ℝ} (l : 0≤L) (b : L≤T) (ξ : ℝ) :
    energyAppellTensor U H (integrated44 U A T ξ)-energyAppellTensor U H (integrated44 U A L ξ)=
      energyAppellTensor 1 H (long44 U A L T ξ) := by
  funext x
  have ch (d : Fin 4 → J) : energyAppell U H d x=
      ∑ c,tensorEntry (chartEntry U) d c*energyAppell 1 H c x := by
    have h := energy_appell_change p zero_le_one a s
      (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) U d x
    rw [static_law_harmonic] at h
    exact h
  have h (i : Fin 4 → J) :
      (∑ d,tensorEntry (chartEntry U⁻¹) i d*energyAppell U H d x)=energyAppell 1 H i x := by
    simp only [ch,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,variance44_cancel p a s]
    simp
  have w (d) := congrFun (long44_projection p a s A l b ξ) d
  simp only [Pi.sub_apply] at w
  simp only [Pi.sub_apply,energyAppellTensor,←sum_sub_distrib,←mul_sub,w,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←h i,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [Complex.ofReal_mul]; ring

end
end SlabHeat3D.EulerSum
