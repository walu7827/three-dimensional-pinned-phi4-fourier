import SlabHeat3D.WickVertex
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
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

variable [Fintype α] (F : α → Phase n M →L[ℝ] ℝ)
local notation "Y" => fun i x => F i x
local notation "W" => harmonicTest hν hg he hs F

/-- Ordinary connected harmonic blocks can only be pairs. -/
theorem harmonic_linear_cumulant {a : α} (ha : a ∈ s) :
    jointCumulant ρ Y s=connectedLegs (fun j => F j (harmonicVector U (F a))) 1 (s.erase a) := by
  have e := marked_appell_integral ρ Y (notMem_erase a s)
    (fun b => harmonic_integrable hν hg he hs ((F a).hasTemperateGrowth.mul (linear_label_growth F b)))
  rw [insert_erase ha] at e
  exact e.trans (congrFun (harmonic_test_linear hν hg he hs F (F a)) _)

/-- R7 (58), R20 after (174). The self-consistent diagonal makes the
quadratic counterterm exactly the internal Wick subtraction. Only the
four external legs survive in a nonempty connected block. -/
theorem harmonic_quartic_cumulant (hne : s.Nonempty) (i : I) :
    insertedOnce v ρ Y s i=if s.card=4 then
      6*∏ j ∈ s,F j (harmonicVector U (siteLeg i)) else 0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  have g (j : α ⊕ (I ⊕ I)) : TG (withInsertions v Y j) := by
    rcases j with a|a|a
    · exact (F a).hasTemperateGrowth
    · exact insertion_growth v a
    · exact insertion_growth v a
  rw [quartic_appell_integral v ρ Y s i (fun b => harmonic_integrable hν hg he hs
    ((insertion_growth v i).mul (label_product_growth g b)))]
  let A := appellCoefficient ρ Y s
  have hA := linear_appell_growth F ρ s
  have hi : Integrable (fun x => quarticInsertion v i x*A x) ρ :=
    harmonic_integrable hν hg he hs ((insertion_growth v i).mul hA)
  obtain ⟨it,zero⟩ := appell_centered ρ Y (fun b =>
    harmonic_integrable hν hg he hs (linear_label_growth F b)) hne
  have e := congrFun (harmonic_test_wick_four hν hg he hs F (siteLeg i) (v i)
    (harmonic_site_variance hν hg he hs i)) s
  have eq (x : Ph) : (siteLeg i x^4-6*v i*siteLeg i x^2+3*v i^2)*A x=
      4*(quarticInsertion v i x*A x)+(3*v i^2)*A x := by
    rw [site_leg_apply,quarticInsertion]
    ring
  change (∫ x,(siteLeg i x^4-6*v i*siteLeg i x^2+3*v i^2)*A x ∂ρ)=_ at e
  simp_rw [eq] at e
  change (∫ x,A x ∂ρ)=0 at zero
  rw [integral_add (hi.const_mul _) (it.const_mul _),integral_const_mul,integral_const_mul,
    zero,mul_zero,add_zero,connectedLegs] at e
  change (∫ x,quarticInsertion v i x*A x ∂ρ)=_
  split_ifs at e ⊢ <;> norm_num [Nat.factorial] at e <;> linarith

theorem energy_quartic_cumulant (a : α → J) (hne : s.Nonempty) (i : I) :
    insertedOnce v ρ (fun j x => energyChart U x (a j)) s i=
      if s.card=4 then 6*∏ j ∈ s,chartEntry U⁻¹ (.inl i) (a j) else 0 := by
  have e := harmonic_quartic_cumulant hν hg he hs (fun j => energyLeg U (a j)) hne i
  simp only [harmonic_vector_energy,site_leg_decode] at e
  exact e

theorem energy_pair_cumulant (a : α → J) {i : α} (hi : i ∈ s) :
    jointCumulant ρ (fun j x => energyChart U x (a j)) s=
      if s.card=2 then ∏ j ∈ s.erase i,(if a j=a i then (1:ℝ) else 0) else 0 := by
  have e := harmonic_linear_cumulant hν hg he hs (fun j => energyLeg U (a j)) hi
  have d (j : α) : energyLeg U (a j) (harmonicVector U (energyLeg U (a i)))=
      if a j=a i then 1 else 0 := by
    rw [harmonic_vector_energy]
    change energyChart U (decodeEnergy U⁻¹ (Pi.single (a j) 1)) (a i)=_
    rw [chart_decode_energy U U⁻¹ (physical_energy_root_inverse hν hg he hs).2.1,Pi.single_apply]
    simp [eq_comm]
  have pos := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  simp only [connectedLegs,card_erase_of_mem hi,show (s.card-1=1) ↔ (s.card=2) by omega] at e
  simp only [d,Nat.factorial_one,Nat.cast_one,one_mul] at e
  exact e

end
end SlabHeat3D
