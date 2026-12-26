import SlabHeat3D.M4ReadSplit
import SlabHeat3D.M4GrWeak

/-!
# M4: the read-back test from the trial polynomial

technical.tex, read-back: with `Z_pol=∑_iO_{j_i}Z_i` the test of (weak) consists of the
properties of `Z_pol` (differentiable, zero at `0`, in `W`), the envelope integral, the two
weighted norms of `Z_pol` and the residual of the microscopic equation. `weakTest2_of_zPol`
assembles `WeakTestFor2` from the last three, stated for the residual of `read_integrand_eq`
(levels, last rise, quadratic descent) with the top coefficients `h_k` of the test
(`exists_coefs`).
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "KEV" => keV (n:=n) (M:=M) one_pos zero_le_one hε hs
local notation "LAM" => lamV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "LAMI" => lamInvV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "PW" => projW (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

set_option maxHeartbeats 4000000 in
/-- **The read-back test from the trial polynomial.** -/
theorem weakTest2_of_zPol (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (hC : ∀ a b,C a b=C b a) (P : ℕ)
    (hn : 0<n) (m mm : ℕ) (hmm : mm+4 ≤ m+1) (c : ℝ) {B ιB aB sB e : ℝ}
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+3 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (F : PS (2*(m+1)))
    (hDF : ((KG (m+1) F-KEV (m+1) (Nat.le_add_left 1 m) (effectiveMatrix one_pos zero_le_one hε hs) F :
        PS (2*(m+1))) : H)=
      (-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (U)⁻¹ C)-
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C))
    (hι : ιB ≤ |∫ r in (0)..B,χ r|)
    (hZB : ‖LAM m c (zPol hε hs b0 Hh sc a τ z χ C P m mm B)‖ ≤ aB*‖F‖)
    (hZs : ∀ r ∈ Icc 0 B,‖LAM m c (zPol hε hs b0 Hh sc a τ z χ C P m mm r)‖ ≤ sB*‖F‖)
    (hR : ∀ x : PS (2*(m+1)),∀ (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k)),
      (∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) →
      ∫ r in (0)..B,|(∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
          (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
          (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
          (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
        riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-
      χ r*((n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((Eg 0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re))| ≤
      e*‖F‖*(‖LAMI m c x‖+‖LAMI m c (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))‖)) :
    WeakTestFor2 (n:=n) (M:=M) one_pos zero_le_one hε hs m c B ιB aB sB e F := by
  refine ⟨χ,zPol hε hs b0 Hh sc a τ z χ C P m mm,zPol' hε hs b0 Hh sc a τ z χ C P m mm,hχ,
    zPol'_cont hε hs b0 Hh sc a τ z hχ C P m mm,
    fun r => zPol_hasDerivAt hε hs b0 Hh sc a τ z χ C hχ P m mm r,
    zPol_zero hε hs b0 Hh sc a τ z χ C P m mm,fun r _ => zPol_W hε hs b0 Hh sc a τ z χ C P m mm (by omega) r,
    hι,hZB,hZs,fun x => ?_⟩
  obtain ⟨h,hh,eh⟩ := exists_coefs one_pos hε hs m x
  refine le_trans (le_of_eq (intervalIntegral.integral_congr fun r _ => ?_)) (hR x h hh eh)
  simp only
  rw [read_integrand_eq hε hs b0 Hh sc a τ z χ C hχ hC P r hn m mm hmm rg Og Eg Qg hD F hDF x h hh eh]

end
end SlabHeat3D
