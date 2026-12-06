import SlabHeat3D.LabelledRemoval
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

theorem row_position (i : S) (R : Fin k → J → ℂ) (z : ℂ) :
    wickA U i (rowWick H R z)=
      rowWick H (slotCons (fun j => if j=Sum.inl i then 1 else 0) R) z := by
  let K := fun a : Fin k → J => z*∏ j,R j (a j)
  let p := fun a x => (energyAppell 1 H a x:ℂ)*K a
  have h (a) : TG (p a) := (Complex.ofRealCLM.hasTemperateGrowth.comp
    (energy_appell_growth 1 H a)).mul (Function.HasTemperateGrowth.const _)
  change wickA U i (fun x => ∑ a,p a x)=_
  rw [wickA_sum _ _ p h]
  funext x
  conv_rhs =>
    unfold rowWick energyAppellTensor
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => J)),Fintype.sum_prod_type,
      sum_comm]
  apply sum_congr rfl
  intro a _
  change wickA U i (p a) x=∑ j : J,(energyAppell 1 H (slotCons j a) x:ℂ)*
    (z*∏ r,slotCons (fun b => if b=Sum.inl i then (1:ℂ) else 0) R r (slotCons j a r))
  simp only [Fin.prod_univ_succ,slotCons,Fin.cons_zero,Fin.cons_succ]
  rw [sum_eq_single (.inl i)]
  · rw [if_pos rfl,one_mul,←slotCons,insert_position hν he hs]
    simp only [wickA,p,wickD_term _ (energy_appell_growth 1 H a),Complex.ofReal_sub,
      Complex.ofReal_mul,K]
    ring
  · intro j _ hj
    simp [hj]
  · simp

end
end SlabHeat3D.EulerSum
