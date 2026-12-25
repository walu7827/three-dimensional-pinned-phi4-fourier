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
open Matrix Finset FiniteMin Tensor EulerSum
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

/-- The face weight `w_σ` decreases in its rate. -/
theorem faceWt_bil_mono {σ σ' : ℝ} (h : σ' ≤ σ) (y : J → ℝ) :
    bil (wdiag (n:=n) (M:=M) (faceWt σ)) y y ≤ bil (wdiag (n:=n) (M:=M) (faceWt σ')) y y := by
  rw [← wsum_bil,← wsum_bil]
  unfold wsum faceWt
  gcongr with l _ l _

/-- **One face rate and one band for the level**: with a positive weight, the face weights `w_{σ_i}` and
bands `E_{R_i}` of the different lemmas are dominated by `w_σ`, `E_R` for `σ=\min σ_i`, `R=\max R_i`. -/
theorem wLeg_face_unify {j : ℕ} {S : Matrix J J ℝ} (hS : S.PosSemidef) {σ σ' : ℝ} (hσ : σ' ≤ σ) {R R' : ℕ}
    (hR : R ≤ R') (h : Fin j) (Z : Ten J j) :
    wLeg S h (wdiag (faceWt σ)) Z ≤ wLeg S h (wdiag (n:=n) (M:=M) (faceWt σ')) Z ∧
      wLeg S h (faceBand R) Z ≤ wLeg S h (faceBand (n:=n) (M:=M) R') Z :=
  ⟨wLeg_mono_bil hS (faceWt_bil_mono hσ) h Z,wLeg_mono_bil hS (faceBand_mono hR) h Z⟩

end
end SlabHeat3D
