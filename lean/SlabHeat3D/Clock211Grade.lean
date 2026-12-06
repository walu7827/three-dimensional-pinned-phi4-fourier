import SlabHeat3D.Clock211Time
import SlabHeat3D.MomentumGrade
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
variable {k : ℕ}
local notation "G" => gibbs n M ν 1 ε
local notation "O" => physicalGrade p zero_le_one a U
local notation "Y" => complexObservable p zero_le_one a U

local notation "Pol" => ParityPolynomial (Phase n M)

private theorem projected211 (x : SlotArray J (k+2)) {f : Phase n M → ℝ}
    (hf : Pol (k+2) f) (low : Pol k (fun z => f z-energySlots U x z))
    (orth : ∀ d<k+2,∀ q,Pol d q → (∫ z,q z*f z ∂G)=0) :
    ((slotObservable p zero_le_one a U x).val : Phase n M → ℝ) =ᵐ[G] f := by
  have m : realTrial p zero_le_one a hf.temperate ∈
      gibbsNextGrade (n:=n) (M:=M) p zero_le_one a k :=
    ⟨real_trial_mem p zero_le_one a hf,
      (real_trial_orthogonal p zero_le_one a _).mpr (orth k (by omega))⟩
  rw [←slot_projection_of_remainder p zero_le_one a U x hf.temperate
    (by simpa using low.scale (-1)),gibbsGradeProjection,Submodule.starProjection_eq_self_iff.mpr m]
  exact (physical_trial_L2 p zero_le_one a hf.temperate).coeFn_toLp

/-- Identify the polynomial representative in (211) with the two real Gibbs
projections used to integrate the generator identity. -/
theorem observable_grade211 (x : ComplexSlots J (k+2)) :
    (Y x : Phase n M → ℂ) =ᵐ[G] O x := by
  obtain ⟨u,pu,ru,ou⟩ := real_grade_all_parities p zero_le_one a U (Complex.re ∘ x)
  obtain ⟨v,pv,rv,ov⟩ := real_grade_all_parities p zero_le_one a U (Complex.im ∘ x)
  have eu := projected211 p a s _ pu ru ou
  have ev := projected211 p a s _ pv rv ov
  let f := fun z => (u z:ℂ)+(v z:ℂ)*Complex.I
  have t : GradeParts (k+2) f := by simpa [GradeParts,Function.comp_def,f] using And.intro pu pv
  have l : GradeParts k (f-energyTop U x) := by
    rw [←(top_parts U x).1] at ru
    rw [←(top_parts U x).2] at rv
    simpa [GradeParts,Function.comp_def,f] using And.intro ru rv
  have e : O x=f := by
    apply physical_grade_eq
    refine ⟨phase_polys_mono (Nat.le_succ _) (parts_phase l),
      parts_test_all p zero_le_one a t ?_ ?_⟩
    · intro d hd q hq; simpa [f] using ou d hd q hq
    · intro d hd q hq; simpa [f] using ov d hd q hq
  rw [e]
  let A := (slotObservable p zero_le_one a U (Complex.re ∘ x)).val
  let C := (slotObservable p zero_le_one a U (Complex.im ∘ x)).val
  let L := Complex.ofRealCLM.compLpL 2 G
  change (⇑(L A + Complex.I • L C)) =ᵐ[G] f
  filter_upwards [Lp.coeFn_add (L A) (Complex.I • L C),Lp.coeFn_smul Complex.I (L C),
    Complex.ofRealCLM.coeFn_compLpL A,Complex.ofRealCLM.coeFn_compLpL C,eu,ev]
    with z h i r t₁ b c
  change L A z = (A z:ℂ) at r
  change L C z = (C z:ℂ) at t₁
  change A z=u z at b
  change C z=v z at c
  rw [h,Pi.add_apply,i,Pi.smul_apply,smul_eq_mul,r,t₁,b,c,mul_comm]

theorem slab_clock211 (g : ℝ → ℂ) (x : ComplexSlots J (k+2)) :
    slabRead ν 1 ε B (fun r => Y (g r • x)) =
      ∫ r in (0:ℝ)..B,g r*clockPair ν 1 ε B (O (symSlots x)) r := by
  rw [grade_sym199 p a s]
  apply intervalIntegral.integral_congr
  intro r _
  have e := observable_grade211 p a s (g r • x)
  have l : O (g r • x)=g r • O x := map_smul (physicalGradeMap p zero_le_one a U) _ _
  rw [l] at e
  have t := (momentumReverse_gibbs (n:=n) (M:=M) ν 1 ε).quasiMeasurePreserving.ae e
  dsimp only [clockPair,truePair]
  rw [Complex.real_smul,Complex.real_smul,mul_left_comm (g r),←integral_const_mul (g r)]
  congr 1
  apply integral_congr_ae
  filter_upwards [t] with z h
  rw [h,Pi.smul_apply,smul_eq_mul,mul_left_comm]

end
end SlabHeat3D.EulerSum
