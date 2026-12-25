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

/-- **The near layers lie in the face band**: `\sum_{l\in\mathrm{near}(R)}‖(\mathsf L_l)_hY‖^2\le⟨(E_{R+1})_hY,Y⟩`. -/
theorem near_layers_band {j : ℕ} (R : ℕ) (h : Fin j) (Y : Ten J j) :
    ∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (n:=n) (M:=M) l) h Y‖^2 ≤
      inner ℝ (legOp (faceBand (n:=n) (M:=M) (R+1)) h Y) Y := by
  unfold layerP faceBand
  rw [inner_diag_leg]
  simp only [norm_legOp_diag_sq]
  rw [Finset.sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hb : faceDepth (jSite (a h))<R+1
  · rw [if_pos hb]
    calc ∑ l ∈ nearSet (n:=n) R,(if (jSite (a h)).1=l then (1:ℝ) else 0)^2
        ≤ ∑ l : Fin (n+1),(if (jSite (a h)).1=l then (1:ℝ) else 0)^2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = 1 := by simp
  · rw [if_neg hb]
    refine le_of_eq (sum_eq_zero fun l hl => ?_)
    have hl' : min l.val (n-l.val) ≤ R := (mem_filter.1 hl).2
    have : (jSite (a h)).1 ≠ l := by
      intro e; apply hb; unfold faceDepth; rw [e]; omega
    simp [this]

/-- **A near-layer cross term is paid by the margin and the band**: for `θ>0`,
`c\,y\sum_{\mathrm{near}(R)}‖(\mathsf L_l)_hY‖\le θy^2+\frac{c^2(2R+2)}{4θ}⟨(E_{R+1})_hY,Y⟩`. -/
theorem near_cross_le {j : ℕ} (R : ℕ) (h : Fin j) (Y : Ten J j) {c y θ : ℝ}
    (hθ : 0<θ) :
    c*y*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (n:=n) (M:=M) l) h Y‖ ≤
      θ*y^2+c^2*(2*R+2)/(4*θ)*inner ℝ (legOp (faceBand (n:=n) (M:=M) (R+1)) h Y) Y := by
  set N := ∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (n:=n) (M:=M) l) h Y‖
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ => norm_nonneg _
  have cs : N^2 ≤ (nearSet (n:=n) R).card*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (n:=n) (M:=M) l) h Y‖^2 :=
    sq_sum_le_card_mul_sum_sq
  have hc' : ((nearSet (n:=n) R).card:ℝ) ≤ 2*R+2 := by exact_mod_cast nearSet_card (n:=n) R
  have hb := near_layers_band (M:=M) R h Y
  have hs0 : 0 ≤ ∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (n:=n) (M:=M) l) h Y‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hN2 : N^2 ≤ (2*R+2)*inner ℝ (legOp (faceBand (n:=n) (M:=M) (R+1)) h Y) Y :=
    cs.trans (mul_le_mul hc' hb hs0 (by positivity))
  -- cyN ≤ θy² + c²N²/(4θ)
  have amgm : c*y*N ≤ θ*y^2+c^2*N^2/(4*θ) := by
    have : 0 ≤ (2*θ*y-c*N)^2 := sq_nonneg _
    have e : θ*y^2+c^2*N^2/(4*θ)=(4*θ^2*y^2+c^2*N^2)/(4*θ) := by field_simp
    rw [e,le_div_iff₀ (by positivity)]; nlinarith
  have : c^2*N^2/(4*θ) ≤ c^2*(2*R+2)/(4*θ)*inner ℝ (legOp (faceBand (n:=n) (M:=M) (R+1)) h Y) Y := by
    rw [div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (sq_nonneg c)) (by positivity)
  linarith

/-- **One leg of the second-line error of `ret2_concrete`** as `ζ'y^2+C'b`: all its terms are
`(\text{coefficient})\,y^2` with `y=‖Y_h‖`, band forms `b_3,b_R,b_N\le b`, the posJ readings
`p_r\le Py`, and the near-layer cross term paid by `near_cross_le`. -/
theorem ret2_term_le {κ : Type*} [Fintype κ] {y T A B K3 e1 c2 N A2 A3 b3 ρ ζ C bR D θ Kb bN b P : ℝ}
    (p : κ → ℝ) (hy : 0 ≤ y) (hT : 0 ≤ T) (hA3 : 0 ≤ A3) (hC : 0 ≤ C) (hKb : 0 ≤ Kb) (hρ : 0 ≤ ρ)
    (hp : ∀ r,p r ≤ P*y) (hb3 : b3 ≤ b) (hbR : bR ≤ b) (hbN : bN ≤ b)
    (hN : K3*T*c2*y*N ≤ θ*y^2+Kb*bN) :
    y*(T*(A+B)*y+K3*(T*(e1*y+c2*N)))+(T*A2*y^2+T*A3*b3)+∑ r,(1/2)*(T*ρ)*(p r*y)+(ζ*y^2+C*bR)+
        D*(1+T)^(-(1:ℝ)/6)*y^2 ≤
      (T*(A+B)+K3*T*e1+T*A2+Fintype.card κ*((1/2)*(T*ρ)*P)+ζ+D*(1+T)^(-(1:ℝ)/6)+θ)*y^2+(T*A3+C+Kb)*b := by
  have hs : ∑ r,(1/2)*(T*ρ)*(p r*y) ≤ Fintype.card κ*((1/2)*(T*ρ)*P)*y^2 := by
    have : ∀ r,(1/2)*(T*ρ)*(p r*y) ≤ (1/2)*(T*ρ)*P*y^2 := fun r => by
      have := mul_le_mul_of_nonneg_right (hp r) hy
      have h0 : 0 ≤ (1/2)*(T*ρ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    calc ∑ r,(1/2)*(T*ρ)*(p r*y) ≤ ∑ _r : κ,(1/2)*(T*ρ)*P*y^2 := sum_le_sum fun r _ => this r
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
  have k1 := mul_le_mul_of_nonneg_left hb3 (mul_nonneg hT hA3)
  have k2 := mul_le_mul_of_nonneg_left hbR hC
  have k3 := mul_le_mul_of_nonneg_left hbN hKb
  nlinarith

end
end SlabHeat3D
