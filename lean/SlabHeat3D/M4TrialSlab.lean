import SlabHeat3D.M4TrialDF
import SlabHeat3D.M4SlabDeriv
import SlabHeat3D.M4SymRec

/-!
# M4: the summed recursion read by an arbitrary test

technical.tex, the proof of (weak): with `Z_i=∑_{l≤P_*}Z_{i,l}` and the source
`S_0=nε𝖱_2C`, the derivative of level `i` is `Y_i+nε𝖱Z_{i-1}` (level zero: `Y_0+χS_0`) with the
level remainder `Y_i=(n𝖢-s_i)Z_i+b_0𝒫(Z_i-Z_{i,P_*})` (`slab_sum_first`, `slab_sum_next`).
Fed to `trial_dF`, the reading `⟨x,∑_i(𝒦O_{j_i}Z_i+O_{j_i}Z_i')+χD_F⟩` becomes the level
remainders, the last rise and the quadratic descent `-χb_02!⟨x_2,E_2D_nC⟩` (`trial_slab`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)
local notation "H" => Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KP" => gibbsK (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

theorem sym_of_fixed {m : ℕ} {x : Ten J m} (hx : ∀ p,permL p x=x) : SlotSymmetric x.ofLp := fun p t => by
  rw [← permL_apply,hx]


/-- The first source `S_0=nε𝖱_2C`. -/
def src0Tr (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : Ten (SlabCoord (Site n M)) 4 := (((n:ℝ)*ε) • riseL (U)⁻¹ 1) (WithLp.toLp 2 (matSlot C))

/-- The summed level `Z_i(r)`. -/
def zTTr (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (P i : ℕ) (r : ℝ) : Ten J (2*i+4) :=
  slabSum one_pos hε hs b0 Hh sc a τ z χ (src0Tr hε hs C) P i r

/-- The level remainder `Y_i=(n𝖢-s_i)Z_i+b_0𝒫(Z_i-Z_{i,P})`. -/
def yTTr (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (P i : ℕ) (r : ℝ) : Ten J (2*i+4) :=
  (n:ℝ) • cSum (D)ᵀ (zTTr hε hs b0 Hh sc a τ z χ C P i r)-sc i • zTTr hε hs b0 Hh sc a τ z χ C P i r+
    b0 • grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r-
      recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r)

/-- The derivative of level `i`. -/
def dTTr (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (P : ℕ) (r : ℝ) : (i : ℕ) → Ten J (2*i+4)
  | 0 => yTTr hε hs b0 Hh sc a τ z χ C P 0 r+χ r • src0Tr hε hs C
  | i+1 => yTTr hε hs b0 Hh sc a τ z χ C P (i+1) r+((n:ℝ)*ε) • riseL (U)⁻¹ (2*i+3) (zTTr hε hs b0 Hh sc a τ z χ C P i r)

theorem dTTr_deriv (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hχ : Continuous χ) (P i : ℕ) (r : ℝ) :
    HasDerivAt (fun u => zTTr hε hs b0 Hh sc a τ z χ C P i u) (dTTr hε hs b0 Hh sc a τ z χ C P r i) r := by
  cases i with
  | zero =>
      have := slab_sum_first one_pos hε hs b0 Hh sc a τ z (src0Tr hε hs C) hχ P r
      convert this using 1
      simp only [dTTr,yTTr,zTTr]; abel
  | succ i =>
      have := slab_sum_next one_pos hε hs b0 Hh sc a τ z (src0Tr hε hs C) hχ P i r
      convert this using 1
      simp only [dTTr,yTTr,zTTr]; abel


theorem src0Tr_fixed (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (p : Equiv.Perm (Fin 4)) : permL p (src0Tr hε hs C)=src0Tr hε hs C := by
  simp only [src0Tr,ContinuousLinearMap.smul_apply,map_smul]
  rw [permL_rise]

theorem zTTr_fixed (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hχ : Continuous χ) (P i : ℕ) (r : ℝ) (p : Equiv.Perm (Fin (2*i+4))) :
    permL p (zTTr hε hs b0 Hh sc a τ z χ C P i r)=zTTr hε hs b0 Hh sc a τ z χ C P i r := by
  simp only [zTTr,slabSum,map_sum]
  exact sum_congr rfl fun l _ => rec_slab_symm _ _ _ _ _ _ _ _ _ hχ _ (src0Tr_fixed hε hs C) i l r p

theorem yTTr_fixed (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hχ : Continuous χ) (P i : ℕ) (r : ℝ) (p : Equiv.Perm (Fin (2*i+4))) :
    permL p (yTTr hε hs b0 Hh sc a τ z χ C P i r)=yTTr hε hs b0 Hh sc a τ z χ C P i r := by
  have hc : permL p (cSum (j:=2*i+4) (D)ᵀ (zTTr hε hs b0 Hh sc a τ z χ C P i r))=
      cSum (D)ᵀ (zTTr hε hs b0 Hh sc a τ z χ C P i r) := by
    rw [← ContinuousLinearMap.mul_apply,(permL_cSum _ p).eq,ContinuousLinearMap.mul_apply,
      zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ]
  have hg : permL p (grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r-
      recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r))=
      grP (U) Hh a τ z (2*i+4) (zTTr hε hs b0 Hh sc a τ z χ C P i r-
      recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r) := by
    rw [← ContinuousLinearMap.mul_apply,(permL_grP _ _ _ _ _ p).eq,ContinuousLinearMap.mul_apply,map_sub,
      zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ,rec_slab_symm _ _ _ _ _ _ _ _ _ hχ _ (src0Tr_fixed hε hs C) i P r p]
  unfold yTTr
  rw [map_add,map_sub,map_smul,map_smul,map_smul,hc,hg,zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ]

theorem dTTr_fixed (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hχ : Continuous χ) (P : ℕ) (r : ℝ) (i : ℕ) (p : Equiv.Perm (Fin (2*i+4))) :
    permL p (dTTr hε hs b0 Hh sc a τ z χ C P r i)=dTTr hε hs b0 Hh sc a τ z χ C P r i := by
  cases i with
  | zero => simp only [dTTr,map_add,map_smul,yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ,src0Tr_fixed hε hs C]
  | succ i =>
      simp only [dTTr,map_add,map_smul,yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ]
      congr 2
      exact permL_rise _ (2*i+3) p _

theorem levelRd_congr (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1)) (A : Matrix I I ℝ)
    (Z Y1 Y2 : ∀ i,SlotArray J (2*(i+1)+2)) (hZ : ∀ i,SlotSymmetric (Z i)) (h1 : ∀ i,SlotSymmetric (Y1 i))
    (h2 : ∀ i,SlotSymmetric (Y2 i)) (e : Y1=Y2) (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    levelRd (ε:=ε) Eg Qg A Z Y1 hZ h1 h i=levelRd (ε:=ε) Eg Qg A Z Y2 hZ h2 h i := by
  subst e; rfl

theorem src0Tr_ofLp (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hC : ∀ a b,C a b=C b a) :
    (src0Tr hε hs C).ofLp=((n:ℝ)*ε) • (fun t : Fin 4 → J => energyR2 (U)⁻¹ C (flat t)) := by
  simp only [src0Tr,ContinuousLinearMap.smul_apply]
  rw [rise_r2 _ hC]; rfl

set_option maxHeartbeats 4000000 in
/-- **The summed recursion plus `χD_F`, read by an arbitrary test** (one time `r`). -/
theorem trial_slab (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (hχ : Continuous χ) (hC : ∀ a b,C a b=C b a) (P : ℕ) (r : ℝ)
    (hn : 0<n) (m mm : ℕ) (hmm : mm+4 ≤ m+1)
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+3 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (w w' : ℕ → PS (2*(m+1)))
    (ew : ∀ i,i ≤ mm → (w i : H)=(O (U) (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp).val)
    (ew' : ∀ i,i ≤ mm → (w' i : H)=(O (U) (dTTr hε hs b0 Hh sc a τ z χ C P r i).ofLp).val)
    (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (eh : ∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ∑ i ∈ range (mm+1),(⟪(x : H),(KP (2*(m+1)) (w i) : H)⟫_ℝ+⟪(x : H),(w' i : H)⟫_ℝ)+
      χ r*⟪(x : H),(-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (U)⁻¹ C)-
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C)⟫_ℝ=
      (∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
          (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
          (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
          (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
        riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re)) := by
  set Yf : ∀ i,SlotArray J (2*(i+1)+2) := fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp with hYf
  set Y : ∀ i,SlotArray J (2*(i+1)+2) := Function.update Yf 0 (dTTr hε hs b0 Hh sc a τ z χ C P r 0).ofLp with hYd
  have hYs : ∀ i,SlotSymmetric (Y i) := fun i => by
    rcases i with _|i
    · simp only [Y,Function.update_self]; exact sym_of_fixed (dTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P r 0)
    · simp only [Y,Function.update_of_ne (Nat.succ_ne_zero i)]
      exact sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P (i+1) r)
  have hsplit : Y 0=Yf 0+(χ r*((n:ℝ)*ε)) • (fun t : Fin (2*(0+1)+2) → J => energyR2 (U)⁻¹ C (flat t)) := by
    simp only [Y,Function.update_self,dTTr,WithLp.ofLp_add,WithLp.ofLp_smul,src0Tr_ofLp hε hs C hC,Yf,smul_smul]
  have key := trial_dF hε hs hn m mm hmm rg Og Eg Qg hD
    (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) (fun i => (dTTr hε hs b0 Hh sc a τ z χ C P r i).ofLp) Y
    (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
    (fun i => sym_of_fixed (dTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P r i)) hYs
    (by simp only [Y,Function.update_self])
    (fun i => by simp only [Y,Function.update_of_ne (Nat.succ_ne_zero i),Yf,dTTr,WithLp.ofLp_add,WithLp.ofLp_smul]; rfl)
    C (χ r) (Yf 0) (sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P 0 r)) hsplit w w' ew ew' x h hh eh
  rw [key]
  have eu : Function.update Y 0 (Yf 0)=Yf := by
    simp only [Y,Function.update_idem,Function.update_eq_self]
  congr 2
  exact sum_congr rfl fun i _ => levelRd_congr _ _ _ _ _ _ _ _ _ eu _ i

end
end SlabHeat3D
