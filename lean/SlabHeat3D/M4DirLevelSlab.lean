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

/-- **The ζ-errors of the return go into the symbol** (le:dir-return, "`|\mathcal R_i|\le ζjN^S_i+η_*`"):
if the second-line error is `E'\le\sum_hW_h(ζ'I+C'E_R)+E'_r`, the bound of `level_hS` holds with the
symbol `Q'=Q+ζ'I+C'E_R` and remainder `b_0E'_r+E_r+E_{sw}`. -/
theorem level_hS_shift {j : ℕ} {Ss Q Cm : Matrix J J ℝ} (Z : Ten J j) {Rn b0 E' Er Esw ζ' C' E'r : ℝ} (R : ℕ)
    (hb0 : 0 ≤ b0)
    (hS : Rn ≤ b0*∑ h,(wLeg Ss h Q Z+wLeg Ss h Cm Z)+(b0*E'+Er+Esw))
    (hE : E' ≤ ∑ h,wLeg Ss h (ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R) Z+E'r) :
    Rn ≤ b0*∑ h,(wLeg Ss h (Q+(ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R)) Z+wLeg Ss h Cm Z)+
      (b0*E'r+Er+Esw) := by
  have e : ∑ h,(wLeg Ss h (Q+(ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R)) Z+wLeg Ss h Cm Z)=
      ∑ h,(wLeg Ss h Q Z+wLeg Ss h Cm Z)+∑ h,wLeg Ss h (ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R) Z := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun h _ => by rw [wLeg_add]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hE hb0
  nlinarith

/-- **The strict symbol with the shifted return** (`hPP` of `level_full` for `Q'=Q+ζ'I+C'E_R`):
from `level_hP` (`\le-(κτ-ζ)W(1)+C W(E_{R_P})`) the margin drops by `2b_0ζ'` and the band
coefficient grows by `2b_0C'`, both bands dominated by `E_{\max(R,R_P)}`. -/
theorem level_hPP_shift {j : ℕ} {Ss RD Q Λ : Matrix J J ℝ} (hSs : Ss.PosSemidef) (Z : Ten J j)
    {τ b0 m C ζ' C' : ℝ} {R RP : ℕ} (hb0 : 0 ≤ b0) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hP : ∑ h,wLeg Ss h (τ • RD+(2*b0) • (Q-Λ)) Z ≤ -m*∑ h,wLeg Ss h 1 Z+C*∑ h,wLeg Ss h (faceBand RP) Z) :
    ∑ h,wLeg Ss h (τ • RD+(2*b0) • ((Q+(ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R))-Λ)) Z ≤
      -(m-2*b0*ζ')*∑ h,wLeg Ss h 1 Z+(C+2*b0*C')*∑ h,wLeg Ss h (faceBand (n:=n) (M:=M) (max R RP)) Z := by
  have e : ∀ h,wLeg Ss h (τ • RD+(2*b0) • ((Q+(ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R))-Λ)) Z=
      wLeg Ss h (τ • RD+(2*b0) • (Q-Λ)) Z+(2*b0*ζ')*wLeg Ss h 1 Z+(2*b0*C')*wLeg Ss h (faceBand (n:=n) (M:=M) R) Z := by
    intro h
    have : τ • RD+(2*b0) • ((Q+(ζ' • (1 : Matrix J J ℝ)+C' • faceBand (n:=n) (M:=M) R))-Λ)=
        (τ • RD+(2*b0) • (Q-Λ))+((2*b0*ζ') • (1 : Matrix J J ℝ)+(2*b0*C') • faceBand (n:=n) (M:=M) R) := by
      simp only [smul_add,smul_sub,smul_smul]; abel
    rw [this,wLeg_add,wLeg_add,wLeg_add,wLeg_smul,wLeg_smul,wLeg_smul,wLeg_smul]; ring
  simp only [e,sum_add_distrib,← mul_sum]
  have b1 : ∑ h,wLeg Ss h (faceBand (n:=n) (M:=M) R) Z ≤ ∑ h,wLeg Ss h (faceBand (n:=n) (M:=M) (max R RP)) Z :=
    sum_le_sum fun h _ => wLeg_mono_bil hSs (faceBand_mono (le_max_left _ _)) h Z
  have b2 : ∑ h,wLeg Ss h (faceBand (n:=n) (M:=M) RP) Z ≤ ∑ h,wLeg Ss h (faceBand (n:=n) (M:=M) (max R RP)) Z :=
    sum_le_sum fun h _ => wLeg_mono_bil hSs (faceBand_mono (le_max_right _ _)) h Z
  have := mul_le_mul_of_nonneg_left b1 (by positivity : (0:ℝ) ≤ 2*b0*C')
  have := mul_le_mul_of_nonneg_left b2 hC
  nlinarith

end
end SlabHeat3D
