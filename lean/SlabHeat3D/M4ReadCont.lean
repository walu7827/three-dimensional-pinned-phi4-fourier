import SlabHeat3D.M4ResSplit
import SlabHeat3D.M4ZPol

/-!
# M4: the readings of the trial are continuous in the slab time

To integrate the five read-back items separately, each reading of the trial by the test must
be integrable in `r`. `read_cont`: for a `ℂ`-linear `L` on symmetric tensors, a fixed array `h` and a
continuous family of symmetric arrays `Y(r)`, `r\mapsto∑_th_t\,\mathrm{Re}\,L(Y(r))_t` is continuous
(finite dimension).
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

theorem read_cont {d : ℕ} (L : symmetricTensors J (d+1) →ₗ[ℂ] symmetricTensors J (d+1))
    (h : SlotArray J (d+1)) (Y : ℝ → SlotArray J (d+1)) (hY : ∀ r,SlotSymmetric (Y r)) (hc : Continuous Y) :
    Continuous fun r => ∑ t,h t*((L (symC (Y r) (hY r))).val t).re := by
  have h1 : Continuous fun r => symC (Y r) (hY r) := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun t => ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply t).comp hc)
  have h2 := (LinearMap.continuous_of_finiteDimensional L).comp h1
  refine continuous_finset_sum _ fun t _ => continuous_const.mul ?_
  exact Complex.continuous_re.comp ((continuous_apply t).comp (continuous_subtype_val.comp h2))

/-- The same for an array of tensors `Z(r)` in `Ten`. -/
theorem read_cont_ten {d : ℕ} (L : symmetricTensors J (d+1) →ₗ[ℂ] symmetricTensors J (d+1))
    (h : SlotArray J (d+1)) (Z : ℝ → Ten J (d+1)) (hZ : ∀ r,SlotSymmetric (Z r).ofLp) (hc : Continuous Z) :
    Continuous fun r => ∑ t,h t*((L (symC (Z r).ofLp (hZ r))).val t).re :=
  read_cont L h (fun r => (Z r).ofLp) hZ ((PiLp.continuous_ofLp 2 _).comp hc)

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs

theorem lvS_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    Continuous fun r => lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i := by
  unfold lvS
  exact continuous_const.mul (continuous_const.mul (read_cont_ten (Eg (i+1)).toLinearMap (h (i+1)) _ _
    (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i)))

theorem riseRd_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    Continuous fun r => riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h i := by
  unfold riseRd
  refine continuous_const.mul (continuous_const.mul ?_)
  have hc : Continuous fun r => slotRaise (U)⁻¹ (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp :=
    (PiLp.continuous_ofLp 2 _).comp ((riseL (U)⁻¹ (2*i+3)).continuous.comp (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i))
  exact read_cont (Eg (i+2)).toLinearMap (h (i+2)) _ (fun r => slot_raise_symmetric _ _) hc

theorem lvL_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    Continuous fun r => lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h i := by
  unfold lvL
  exact continuous_const.mul (continuous_const.mul (read_cont_ten (Eg (i+1)).toLinearMap _ _ _
    (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i)))

theorem lvA_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    Continuous fun r => lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i := by
  unfold lvA
  refine continuous_const.mul (continuous_const.mul (Continuous.sub ?_ ?_))
  · exact read_cont_ten (Eg (i+1)).toLinearMap (h (i+1)) _ _
      ((cSum (j:=2*i+4) (energyDriftMatrix (U)).transpose).continuous.comp (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i))
  · exact read_cont_ten ((Eg (i+1)).toLinearMap ∘ₗ Qg (i+1)) (h (i+1)) _ _ (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i)

theorem lvG_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (i : ℕ) :
    Continuous fun r => lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i := by
  unfold lvG
  refine continuous_const.mul (continuous_const.mul ?_)
  exact read_cont_ten (Eg (i+1)).toLinearMap (h (i+1)) _ _
    ((grP (U) Hh a τ z (2*i+4)).continuous.comp ((zTTr_cont hε hs b0 Hh sc a τ z hχ C P i).sub
      (rec_slab_cont (U) (U)⁻¹ ε b0 Hh sc a τ z (src0Tr hε hs C) hχ i P)))

end
end SlabHeat3D
