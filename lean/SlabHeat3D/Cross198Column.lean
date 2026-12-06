import SlabHeat3D.Cross198Factor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "v₀" => hartreeProfile n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "X" => ComplexSlots J 6
local notation "C₆" => topColumns J 6
local notation "C₅" => principalRows J (show 5≤6 by decide)
local notation "T" => DegreeIndex J 5
local notation "Z₅" => symmetricDegrees J 5
local notation "H₄" => ComplexSlots J 4
local notation "r₄" => fun K : X => (-120*(ε:ℂ)) • return197 U false (Equiv.refl _) K

def fourth198 (H : H₄) (a : T) :=
  if e : a.1=(4 : Fin 6) then factorialInput H (a.2 ∘ (finCongr (show a.1.val=4 from congrArg Fin.val e)).symm) else 0

omit [NeZero M] in
theorem fourth_sym198 (H : H₄) (h : ∀ σ a,H (slotPerm σ a)=H a) : fourth198 H ∈ Z₅ := by
  intro i σ a
  by_cases e : i=(4 : Fin 6)
  · subst i
    simp [fourth198,factorialInput,h]
  simp [fourth198,e]

omit [NeZero M] in
theorem fourth_sub198 (H L : H₄) : fourth198 (H-L)=fourth198 H-fourth198 L := by
  funext ⟨i,a⟩
  by_cases e : i=(4 : Fin 6)
  · subst i
    simp [fourth198,factorialInput,mul_sub]
  simp [fourth198,e]

theorem fourth_eval198 (H : H₄) :
    lowerEvaluation U γ (fourth198 H)=energyAppellTensor U γ H := by
  funext x
  rw [←factorial_input_evaluation]
  unfold lowerEvaluation
  rw [Fintype.sum_sigma,sum_eq_single (4 : Fin 6)]
  · rfl
  · intro i _ e
    simp [fourth198,e]
  · simp

theorem fourth_length198 (H : H₄) :
    cLength (fourth198 H)=Real.sqrt ((4:ℕ).factorial:ℝ)*cLength H := by
  unfold cLength cMass
  rw [Fintype.sum_sigma,sum_eq_single (4 : Fin 6)]
  · change Real.sqrt (∑ a,‖factorialInput H a‖^2)=_
    rw [factorial_input_power,Real.sqrt_mul (by positivity)]
  · intro i _ e
    simp [fourth198,e]
  · simp

theorem column198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a) (a : T) :
    (∑ d,((ε*degreeFirst U v₀ ρ (C₅ a) (C₆ d):ℝ):ℂ)*factorialInput K d)=
      fourth198 (r₄ K) a := by
  simp_rw [←degree_gram_first_at_zero]
  obtain ⟨i,b⟩ := a
  change (∑ d,(derivative198 p hg he hs b d:ℂ)*factorialInput K d)=_
  by_cases e : i=(4 : Fin 6)
  · subst i
    exact congrFun (factor198 p hg he hs K hk) b
  have ne : i.val≠4 := fun h => e (Fin.ext h)
  simp [derivative_lower198 p hg he hs i.isLt ne,fourth198,e]

end
end SlabHeat3D.EulerSum
