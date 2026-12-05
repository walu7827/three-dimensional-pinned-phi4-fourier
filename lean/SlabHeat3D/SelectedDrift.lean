import SlabHeat3D.DiagonalDriftFirstLine
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)

/-- R20 C_j, acting on all coefficient legs by the transpose. -/
def harmonicAction (W : Matrix I I ℝ) (K : X → ℂ) (a : X) :=
  ∑ h,driftLeg W h K a

def selectedDrift (W A : Matrix I I ℝ) (K : X → ℂ) (a : X) :=
  ∑ s : LegPair (k+1),twoLegAction A s
    (fun t => ∑ h ∈ s.val,driftLeg W h K t) a

def allPairs (A : Matrix I I ℝ) (K : X → ℂ) (a : X) :=
  ∑ s : LegPair (k+1),twoLegAction A s K a

theorem harmonic_action_symmetric (W : Matrix I I ℝ) {K : X → ℂ}
    (hk : ∀ p t,K (slotPerm p t)=K t) (p : Equiv.Perm (Fin (k+1))) (a : X) :
    harmonicAction W K (slotPerm p a)=harmonicAction W K a := by
  simp only [harmonicAction,perm_drift_leg W p _ hk]
  exact Equiv.sum_comp p (fun h => driftLeg W h K a)

theorem selected_drift_symmetric (W A : Matrix I I ℝ) {K : X → ℂ}
    (hk : ∀ p t,K (slotPerm p t)=K t) (p : Equiv.Perm (Fin (k+1))) (a : X) :
    selectedDrift W A K (slotPerm p a)=selectedDrift W A K a := by
  unfold selectedDrift
  conv_rhs => rw [←Equiv.sum_comp (permLegPair p)]
  apply sum_congr rfl; intro s _
  rw [perm_two_leg]
  congr 1
  funext t
  change (∑ h ∈ s.val,driftLeg W h K (slotPerm p t))=
    ∑ h ∈ s.val.map p.toEmbedding,driftLeg W h K t
  rw [sum_map]
  exact sum_congr rfl (fun h _ => perm_drift_leg W p h hk t)

/-- Subtracting the Gram correction on C_j K cancels exactly the
unselected legs. No division by the coupling is involved. -/
theorem selected_leg_cancellation (W A : Matrix I I ℝ) (ε : ℝ) (K : X → ℂ) :
    diagonalDriftApprox W A ε K =
      harmonicAction W K-(3*(ε:ℂ)) • allPairs A (harmonicAction W K)+
        (3*(ε:ℂ)) • selectedDrift W A K := by
  have e (s : LegPair (k+1)) (t : X) :
      harmonicAction W K t=(∑ h ∈ s.val,driftLeg W h K t)+
        ∑ h : Fin (k+1) with h ∉ s.val,driftLeg W h K t := by
    simpa using (sum_filter_add_sum_filter_not univ (fun h => h ∈ s.val)
      (fun h => driftLeg W h K t)).symm
  have f (s : LegPair (k+1)) (a : X) :
      twoLegAction A s (harmonicAction W K) a=
        twoLegAction A s (fun t => ∑ h ∈ s.val,driftLeg W h K t) a+
        twoLegAction A s (fun t => ∑ h : Fin (k+1) with h ∉ s.val,driftLeg W h K t) a := by
    simp only [twoLegAction,e s,mul_add,sum_add_distrib]
  funext a
  simp only [diagonalDriftApprox,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    allPairs,selectedDrift,f,sum_add_distrib]
  unfold harmonicAction
  ring

end
end SlabHeat3D
