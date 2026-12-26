import SlabHeat3D.M4DFRead

/-!
# M4: the first source cancels against `D_F`

technical.tex, end of the proof of (weak): "On the left the first source and the full quadratic
descent give `-⟨x,D_F⟩∫χ`". With `Y_0=Y_0^r+χnε𝖱_2C` (the first source split off the level-zero
remainder), the reading `trial_read` plus `χ⟨x,D_F⟩` (`dF_read`) loses the source exactly: both
meet the same Gram operator `E_4`. What is left is the level-zero remainder `Y_0^r`, the higher
levels, the last rise, and `-χb_02!⟨x_2,E_2D_nC⟩`, which the first descent of level zero cancels
up to the errors of `first_line_rec` (`trial_dF`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KP" => gibbsK (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

set_option maxHeartbeats 4000000 in
/-- **The trial plus `χD_F`, read by an arbitrary test.** -/
theorem trial_dF (hn : 0<n) (m mm : ℕ) (hmm : mm+4 ≤ m+1)
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+3 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (Z Z' Y : ∀ i,SlotArray J (2*(i+1)+2)) (hZ : ∀ i,SlotSymmetric (Z i)) (hZ' : ∀ i,SlotSymmetric (Z' i))
    (hY : ∀ i,SlotSymmetric (Y i)) (hY0 : Z' 0=Y 0)
    (hrec : ∀ i,Z' (i+1)=Y (i+1)+((n:ℝ)*ε) • slotRaise (U)⁻¹ (Z i))
    (C : Matrix J J ℝ) (c : ℝ) (Yr : SlotArray J (2*(0+1)+2)) (hYr : SlotSymmetric Yr)
    (hsplit : Y 0=Yr+(c*((n:ℝ)*ε)) • (fun t : Fin (2*(0+1)+2) → J => energyR2 (U)⁻¹ C (flat t)))
    (w w' : ℕ → PS (2*(m+1))) (ew : ∀ i,i ≤ mm → (w i : H)=(O (U) (Z i)).val)
    (ew' : ∀ i,i ≤ mm → (w' i : H)=(O (U) (Z' i)).val)
    (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (eh : ∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ∑ i ∈ range (mm+1),(⟪(x : H),(KP (2*(m+1)) (w i) : H)⟫_ℝ+⟪(x : H),(w' i : H)⟫_ℝ)+
      c*⟪(x : H),(-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (U)⁻¹ C)-
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C)⟫_ℝ=
      (∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ Z (Function.update Y 0 Yr) hZ
          (fun i => by rcases i with _|i <;> simp [Function.update] <;> first | exact hYr | exact hY _) h i)-
        riseRd (ε:=ε) Eg (U)⁻¹ Z h mm-
      c*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re)) := by
  have inv : (U)⁻¹*(U)=1 := (physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).1
  rw [trial_read one_pos zero_le_one hε hn m mm hmm inv rg Og Eg Qg hD Z Z' Y hZ hZ' hY hY0 hrec w w' ew ew' x h hh eh,
    dF_read hε hs m (by omega) (hD 0 (by omega)) (hD 1 (by omega)) C x h hh eh]
  rw [sum_range_succ' _ mm,sum_range_succ' _ mm]
  have rest : ∀ i ∈ range mm,levelRd (ε:=ε) Eg Qg (U)⁻¹ Z Y hZ hY h (i+1)=levelRd (ε:=ε) Eg Qg (U)⁻¹ Z (Function.update Y 0 Yr) hZ
      (fun i => by rcases i with _|i <;> simp [Function.update] <;> first | exact hYr | exact hY _) h (i+1) := by
    intro i _
    simp only [levelRd]
    congr 4
  rw [sum_congr rfl rest]
  have hr2 := r2_sym (U)⁻¹ C
  have hs' : SlotSymmetric (Yr+(c*((n:ℝ)*ε)) • (fun t : Fin (2*(0+1)+2) → J => energyR2 (U)⁻¹ C (flat t))) := by
    rw [← hsplit]; exact hY 0
  have e0 : symC (Y 0) (hY 0)=symC (Yr+(c*((n:ℝ)*ε)) • (fun t : Fin (2*(0+1)+2) → J => energyR2 (U)⁻¹ C (flat t))) hs' := by
    apply Subtype.ext; funext s; simp [symC,cSlots,hsplit]
  have l0 : levelRd (ε:=ε) Eg Qg (U)⁻¹ Z Y hZ hY h 0=levelRd (ε:=ε) Eg Qg (U)⁻¹ Z (Function.update Y 0 Yr) hZ
      (fun i => by rcases i with _|i <;> simp [Function.update] <;> first | exact hYr | exact hY _) h 0+
      ((2*(0+1)+2).factorial:ℝ)*((c*((n:ℝ)*ε))*∑ t,h (0+1) t*((Eg (0+1) (symC (fun t : Fin (2*(0+1)+2) → J =>
        energyR2 (U)⁻¹ C (flat t)) hr2)).val t).re) := by
    simp only [levelRd]
    rw [e0,symC_add_smul hYr hr2 _ hs',map_add,map_smul]
    have e2 := re_sum_lin (h (0+1)) (Eg (0+1) (symC Yr hYr)).val
      (Eg (0+1) (symC (fun t : Fin (2*(0+1)+2) → J => energyR2 (U)⁻¹ C (flat t)) hr2)).val (c*((n:ℝ)*ε))
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower] at e2 ⊢
    rw [e2]
    have eu : symC (Function.update Y 0 Yr 0) (by simp [Function.update]; exact hYr)=symC Yr hYr := by
      apply Subtype.ext; funext s; simp [symC,cSlots,Function.update]
    simp only [Function.update_self] 
    ring
  rw [l0]
  ring

end
end SlabHeat3D
