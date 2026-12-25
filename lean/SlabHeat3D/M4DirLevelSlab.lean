import SlabHeat3D.M4DirLevelFull
import SlabHeat3D.M4DirEnergySlab

/-!
# M4, pr:dir-energy: the one-level inequality in the form of the slab recursion

`level_hmain` turns the conclusion of `level_full` (generator `n\mathsf C Z-sZ`, insertion `P_z`, rise
term `2\mathrm{Rise}`) into the hypothesis `hmain` of `dir_energy_slab`/`dir_interval_slab` at level `i`:
generator `slabA`, insertion `slabPc`, rise `⟨\mathcal S_{j_{i+1}}Z_{i+1},nε\mathsf RZ_i⟩` (absent at the top
level), once the remainders are `\le η`.
-/

namespace SlabHeat3D
open Matrix Finset FiniteMin Tensor
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

theorem slabA_apply (V : Matrix (Site n M) (Site n M) ℝ) (sc : ℕ → ℝ) (i : ℕ) (Z : Ten J (2*i+4)) :
    slabA V sc i Z=(n:ℝ) • cSum (energyDriftMatrix V)ᵀ Z-sc i • Z := by
  simp only [slabA,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

/-- **The one-level inequality as `hmain`.** `Rise` is the rise term of level `i` (the pairing with
level `i+1` below the top, `0` at the top), and `Rem` the remainders of `level_full`. -/
theorem level_hmain {V0 : Matrix (Site n M) (Site n M) ℝ} (sc : ℕ → ℝ) (Hh b0 : ℝ)
    {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (i : ℕ) (S S' : Matrix J J ℝ)
    (Z : Ten J (2*i+4)) (Rise Rem ξ N η : ℝ)
    (hL : -∑ h,wLeg S h S' Z+2*inner ℝ (prodOp (fun _ => S) Z) ((n:ℝ) • cSum (energyDriftMatrix V0)ᵀ Z-sc i • Z)+
        2*b0*inner ℝ (prodOp (fun _ => S) Z) (slabPc V0 Hh a τ z i Z)+2*Rise ≤ -ξ*N+Rem)
    (hR : Rem ≤ η) :
    -∑ h,wLeg S h S' Z+(2*inner ℝ (prodOp (fun _ => S) Z) (slabA V0 sc i Z)+
        2*b0*inner ℝ (prodOp (fun _ => S) Z) (slabPc V0 Hh a τ z i Z))+2*Rise ≤ -ξ*N+η := by
  rw [slabA_apply]; linarith

end
end SlabHeat3D
