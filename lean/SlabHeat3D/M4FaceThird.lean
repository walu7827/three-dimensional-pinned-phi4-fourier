import SlabHeat3D.M4FaceFiber
import SlabHeat3D.M4DirFace
import SlabHeat3D.M4GrLayer
import SlabHeat3D.M4OffNorm

/-!
# M4: le:dir-face, third line

directional.tex, proof of le:dir-face: "let `C'` be the sum of the generators of the other legs and
`D'=-(C'+C'^*)/2` … `z_ξ=𝒱Z_i` satisfies, on the marked leg, `(B_1+iξ)z_ξ=𝒱(𝖢_jZ_i)(ξ)+g`".
Here `A=C'-σ` (`σ>0`); then `-2⟨v,Av⟩=∑_a ω(a)v(a)²` with
`ω(a)=2σ+2∑_{l≠r}γ(a_l)`, `γ` the friction on the momentum coordinates. This weight is diagonal in
the tensor labels and does not see the marked leg, so the fibre estimates of the marked leg are
multiplied by `ω` and summed: no square root of `D'` is needed.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The friction on the momentum coordinates. -/
def gJ : J → ℝ := Sum.elim 0 friction

theorem gJ_nonneg (c : J) : 0 ≤ gJ c := by
  cases c with
  | inl _ => simp [gJ]
  | inr i => show 0 ≤ friction i; unfold friction; split_ifs <;> try norm_num

theorem tinnerT {j : ℕ} (K L : Ten J j) : ⟪K,L⟫=∑ a,K.ofLp a*L.ofLp a := by
  simp only [PiLp.inner_apply,rinner]

/-- `⟨(B_1)_lv,v⟩=-∑_aγ(a_l)v(a)²`, `B_1=(energyDriftMatrix U)ᵀ`. -/
theorem inner_drift_leg {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (l : Fin j) (v : Ten J j) :
    ⟪legOp (energyDriftMatrix U)ᵀ l v,v⟫=-∑ a,gJ (a l)*v.ofLp a^2 := by
  have h1 : ⟪legOp (energyDriftMatrix U)ᵀ l v,v⟫=⟪legOp (energyDriftMatrix U) l v,v⟫ := by
    rw [inner_legOp,real_inner_comm,transpose_transpose]
  have h2 : ⟪legOp ((energyDriftMatrix U)ᵀ+energyDriftMatrix U) l v,v⟫=
      (-2:ℝ)*⟪legOp faceGamma l v,v⟫ := by
    rw [drift_add_transpose hu,legOp_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left]
  rw [legOp_add,ContinuousLinearMap.add_apply,inner_add_left,← h1] at h2
  have h3 : ⟪legOp (faceGamma (n:=n) (M:=M)) l v,v⟫=∑ a,gJ (a l)*v.ofLp a^2 := by
    rw [faceGamma_diag,tinnerT]
    exact sum_congr rfl fun a _ => by rw [legOp_diag_apply]; simp only [gJ]; ring
  linarith

variable {j : ℕ}

/-- The generator of the legs other than `r`, shifted by `-σ`. -/
def oGen (U : Matrix I I ℝ) (r : Fin j) (σ : ℝ) : Ten J j →L[ℝ] Ten J j :=
  (∑ l : {i // i ≠ r},legOp (energyDriftMatrix U)ᵀ l.1)-σ • (1 : Ten J j →L[ℝ] Ten J j)

/-- The weight `ω(a)=2σ+2∑_{l≠r}γ(a_l)`. -/
def oW (r : Fin j) (σ : ℝ) (a : Fin j → J) : ℝ := 2*σ+2*∑ l : {i // i ≠ r},gJ (a l.1)

theorem oW_nonneg (r : Fin j) {σ : ℝ} (hσ : 0 ≤ σ) (a : Fin j → J) : 0 ≤ oW r σ a := by
  have := sum_nonneg fun (l : {i // i ≠ r}) (_ : l ∈ univ) => gJ_nonneg (a l.1)
  unfold oW; linarith

theorem oW_split (r : Fin j) (σ : ℝ) (c c' : J) (ρ : {i // i ≠ r} → J) :
    oW r σ ((Equiv.piSplitAt r (fun _ => J)).symm (c,ρ))=oW r σ ((Equiv.piSplitAt r (fun _ => J)).symm (c',ρ)) := by
  unfold oW; congr 2
  refine sum_congr rfl fun l _ => ?_
  simp [Equiv.piSplitAt,l.2]

theorem neg_two_inner_oGen {U : Matrix I I ℝ} (hu : Uᵀ=U) (r : Fin j) (σ : ℝ) (v : Ten J j) :
    -2*⟪v,oGen U r σ v⟫=∑ a,oW r σ a*v.ofLp a^2 := by
  have e : ∀ l : {i // i ≠ r},⟪v,legOp (energyDriftMatrix U)ᵀ l.1 v⟫=-∑ a,gJ (a l.1)*v.ofLp a^2 :=
    fun l => by rw [real_inner_comm]; exact inner_drift_leg hu l.1 v
  rw [oGen,ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.sum_apply,inner_sum,
    sum_congr rfl fun l _ => e l,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    real_inner_smul_right,real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq,sum_neg_distrib,
    sum_comm]
  simp only [Real.norm_eq_abs,sq_abs]
  calc -2*(-(∑ a,∑ l : {i // i ≠ r},gJ (a l.1)*v.ofLp a^2)-σ*∑ a,v.ofLp a^2)=
      ∑ a,(2*σ*v.ofLp a^2+2*∑ l : {i // i ≠ r},gJ (a l.1)*v.ofLp a^2) := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]; ring
    _=_ := sum_congr rfl fun a _ => by unfold oW; rw [← sum_mul]; ring

theorem oGen_diss {U : Matrix I I ℝ} (hu : Uᵀ=U) (r : Fin j) (σ : ℝ) (v : Ten J j) :
    ⟪v,oGen U r σ v⟫ ≤ -σ*‖v‖^2 := by
  have h := neg_two_inner_oGen hu r σ v
  have : σ*2*‖v‖^2 ≤ ∑ a,oW r σ a*v.ofLp a^2 := by
    rw [EuclideanSpace.norm_sq_eq,mul_sum]
    refine sum_le_sum fun a _ => ?_
    have := sum_nonneg fun (l : {i // i ≠ r}) (_ : l ∈ univ) => gJ_nonneg (a l.1)
    simp only [Real.norm_eq_abs,sq_abs,oW]; nlinarith [sq_nonneg (v.ofLp a)]
  linarith

theorem commute_smul_one (T : Ten J j →L[ℝ] Ten J j) (σ : ℝ) :
    Commute T (σ • (1 : Ten J j →L[ℝ] Ten J j)) := by
  rw [← Algebra.algebraMap_eq_smul_one]; exact (Algebra.commutes σ T).symm

theorem legOp_commute_ne (A B : Matrix J J ℝ) {r l : Fin j} (h : r ≠ l) :
    Commute (legOp A r) (legOp B l) := legOp_comm A B h

theorem commute_oGen (U : Matrix I I ℝ) (r : Fin j) (σ : ℝ) (A : Matrix J J ℝ) :
    Commute (legOp A r) (oGen U r σ) := by
  unfold oGen
  refine Commute.sub_right (Commute.sum_right _ _ _ fun l _ => legOp_comm A _ (Ne.symm l.2))
    (commute_smul_one _ σ)

theorem commute_cSum_oGen (U : Matrix I I ℝ) (r : Fin j) (σ : ℝ) :
    Commute (cSum (energyDriftMatrix U)ᵀ) (oGen U r σ) := by
  unfold oGen cSum
  refine Commute.sub_right (Commute.sum_right _ _ _ fun l _ => Commute.sum_left _ _ _ fun k _ => ?_)
    (commute_smul_one _ σ)
  by_cases h : k=l.1
  · subst h; exact Commute.refl _
  · exact legOp_comm _ _ h

theorem cSum_split_leg (B : Matrix J J ℝ) (r : Fin j) :
    cSum B=legOp B r+∑ l : {i // i ≠ r},legOp B l.1 := by
  unfold cSum
  rw [← add_sum_erase _ _ (mem_univ r)]
  congr 1
  exact Finset.sum_subtype _ (fun x => by simp) _

/-- The fibre weight `ω` at the other labels `ρ`. -/
def oWf (r : Fin j) (σ : ℝ) (ρ : {i // i ≠ r} → J) : ℝ := 2*σ+2*∑ l : {i // i ≠ r},gJ (ρ l)

theorem oWf_nonneg (r : Fin j) {σ : ℝ} (hσ : 0 ≤ σ) (ρ : {i // i ≠ r} → J) : 0 ≤ oWf r σ ρ := by
  have := sum_nonneg fun (l : {i // i ≠ r}) (_ : l ∈ univ) => gJ_nonneg (ρ l)
  unfold oWf; linarith

theorem oW_fibre (r : Fin j) (σ : ℝ) (c : J) (ρ : {i // i ≠ r} → J) :
    oW r σ ((Equiv.piSplitAt r (fun _ => J)).symm (c,ρ))=oWf r σ ρ := by
  unfold oW oWf; congr 2
  refine sum_congr rfl fun l _ => ?_
  simp [Equiv.piSplitAt,l.2]

/-- **The weighted sum in fibres.** `∑_aω(a)(d(a_r)v(a))²=∑_ρω(ρ)∑_cd(c)²v_ρ(c)²`. -/
theorem weighted_fibre (r : Fin j) (σ : ℝ) (d : J → ℝ) (v : Ten J j) :
    ∑ a,oW r σ a*(legOp (diagonal d) r v).ofLp a^2=∑ ρ,oWf r σ ρ*∑ c,d c^2*fibre r v ρ c^2 := by
  rw [sum_split r]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [legOp_diag_apply,oW_fibre,split_symm_apply,fibre]; ring

theorem fibre_add (r : Fin j) (K L : Ten J j) (ρ : {i // i ≠ r} → J) (c : J) :
    fibre r (K+L) ρ c=fibre r K ρ c+fibre r L ρ c := rfl
theorem fibre_sub (r : Fin j) (K L : Ten J j) (ρ : {i // i ≠ r} → J) (c : J) :
    fibre r (K-L) ρ c=fibre r K ρ c-fibre r L ρ c := rfl
theorem fibre_smul (r : Fin j) (t : ℝ) (K : Ten J j) (ρ : {i // i ≠ r} → J) (c : J) :
    fibre r (t • K) ρ c=t*fibre r K ρ c := rfl
theorem fibre_neg (r : Fin j) (K : Ten J j) (ρ : {i // i ≠ r} → J) (c : J) :
    fibre r (-K) ρ c=-fibre r K ρ c := rfl

/-- **The fibre equations of the marked leg.** With `x+iy=(-A-iξ)^{-1}Z`, `A=C'-σ`:
`(B_1+σ)x_ρ+ξy_ρ=Z_ρ+(𝖢x)_ρ`, `(B_1+σ)y_ρ-ξx_ρ=(𝖢y)_ρ`, and `𝖢x`, `𝖢y` are the
resolvent of `𝖢Z` (`𝖢` commutes with `A`). -/
theorem fibre_eqs {U : Matrix I I ℝ} (hu : Uᵀ=U) (r : Fin j) {σ : ℝ} (hσ : 0<σ) (Z : Ten J j) (ξ : ℝ)
    (ρ : {i // i ≠ r} → J) (c : J) :
    ((energyDriftMatrix U)ᵀ *ᵥ fibre r (resX (oGen U r σ) Z ξ) ρ) c+σ*fibre r (resX (oGen U r σ) Z ξ) ρ c+
      ξ*fibre r (resY (oGen U r σ) Z ξ) ρ c=
      fibre r Z ρ c+fibre r (resX (oGen U r σ) (cSum (energyDriftMatrix U)ᵀ Z) ξ) ρ c ∧
    ((energyDriftMatrix U)ᵀ *ᵥ fibre r (resY (oGen U r σ) Z ξ) ρ) c+σ*fibre r (resY (oGen U r σ) Z ξ) ρ c-
      ξ*fibre r (resX (oGen U r σ) Z ξ) ρ c=
      fibre r (resY (oGen U r σ) (cSum (energyDriftMatrix U)ᵀ Z) ξ) ρ c := by
  set A := oGen U r σ
  set B := (energyDriftMatrix U)ᵀ
  set S := ∑ l : {i // i ≠ r},legOp B l.1
  have hA := oGen_diss hu r σ
  obtain ⟨e1,e2⟩ := res_eq A hσ hA Z ξ
  obtain ⟨c1,c2⟩ := res_comm A (cSum B) (commute_cSum_oGen U r σ) hσ hA Z ξ
  rw [← c1,← c2]
  have hAv : ∀ v,A v=S v-σ • v := fun v => by
    simp only [A,oGen,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]; rfl
  have hC : ∀ v,cSum B v=legOp B r v+S v := fun v => by
    rw [cSum_split_leg B r]; rfl
  have hmv : ∀ v,(B *ᵥ fibre r v ρ) c=fibre r (legOp B r v) ρ c := fun v => by
    rw [fibre_legOp]; rfl
  set x := resX A Z ξ
  set y := resY A Z ξ
  have f1 := congrArg (fun K => fibre r K ρ c) e1
  have f2 := congrArg (fun K => fibre r K ρ c) e2
  simp only [hAv,fibre_add,fibre_sub,fibre_smul,fibre_neg] at f1 f2
  rw [hmv,hmv,hC,hC,fibre_add,fibre_add]
  have z0 : fibre r (0 : Ten J j) ρ c=0 := rfl
  rw [z0] at f2
  constructor <;> linarith

theorem wJ_add_le (b : ℝ) (X V : J → ℝ) : wJ b (fun c => X c+V c) ≤ 2*wJ b X+2*wJ b V := by
  rw [wJ_sumJ,wJ_sumJ,wJ_sumJ,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  nlinarith [mul_nonneg (sq_nonneg (mwt b n (EulerSum.jSite c).1.val)) (sq_nonneg (X c-V c))]

theorem wJ_le_sq {b : ℝ} (hb : 0 ≤ b) (X : J → ℝ) : wJ b X ≤ ∑ c,X c^2 := by
  rw [wJ_sumJ]
  refine sum_le_sum fun c _ => ?_
  have h1 := mwt_le_one hb n (EulerSum.jSite c).1.val
  have h0 := (mwt_pos b n (EulerSum.jSite c).1.val).le
  have : mwt b n (EulerSum.jSite c).1.val^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (X c)]

theorem fJ_eq (X : J → ℝ) : fJ X=∑ c,gJ c*X c^2 := by
  rw [fJ,Fintype.sum_sum_type]; simp [gJ]

theorem fJ_nonneg (X : J → ℝ) : 0 ≤ fJ X := by
  rw [fJ_eq]; exact sum_nonneg fun c _ => mul_nonneg (gJ_nonneg c) (sq_nonneg _)

/-- **The marked-leg fibre at every frequency.** Bounded frequencies by [fiber_low], large ones by
[fiber_high]; the source `F=Z+P_X`, `G=P_Y` has a frequency-independent part `Z`, which is paid
with the integrable factor `(1+ξ²)^{-1}`. -/
theorem fiber_comb {ν : ℝ} (hν : 0<ν) {κ : ℝ} (hκ : 0<κ) :
    ∃ b0>0,∃ η₀>0,∃ C1 ≥ 0,∃ C2 ≥ 0,∃ C3 ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4)
      (c σ ξ : ℝ) (X Y Z PX PY : SlabCoord (Site n M) → ℝ),2 ≤ n → 0 ≤ σ → σ ≤ 1 →
      (∀ i,|3*ε*(hartreeProfile n M hν zero_le_one hε hs i-c)| ≤ η₀) →
      (∀ k,((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ X) k+σ*X k+ξ*Y k=Z k+PX k) →
      (∀ k,((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ Y) k+σ*Y k-ξ*X k=PY k) →
      wJ κ X+wJ κ Y ≤ C1*(fJ X+fJ Y)+C2*(wJ b0 PX+wJ b0 PY)+C3*(1+ξ^2)⁻¹*∑ k,Z k^2 := by
  obtain ⟨t,ht,S₁,hS₁,high⟩ := fiber_high hν
  set R := 2*S₁+2
  have hR : 0 ≤ R := by positivity
  obtain ⟨b,hb,η₀,hη₀,C,hC,low⟩ := fiber_low hν hκ R hR
  set β := min κ (t/2)
  have hβ : 0<β := lt_min hκ (by linarith)
  set b0 := min b β
  have hb0 : 0<b0 := lt_min hb hβ
  refine ⟨b0,hb0,η₀,hη₀,C,hC,2*C+8,by positivity,2*C*(1+R^2)+16,by positivity,?_⟩
  intro n M _ ε hε hs c σ ξ X Y Z PX PY hn hσ0 hσ1 hv hX hY
  have hZ0 : 0 ≤ ∑ k,Z k^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf : 0 ≤ fJ X+fJ Y := add_nonneg (fJ_nonneg _) (fJ_nonneg _)
  have hP := add_nonneg (wJ_nonneg (n:=n) (M:=M) b0 PX) (wJ_nonneg (n:=n) (M:=M) b0 PY)
  have hq : 0<1+ξ^2 := by positivity
  by_cases hξ : |ξ| ≤ R
  · have h := low n M hε hs c σ ξ X Y (fun k => Z k+PX k) PY hn hσ0 hσ1 hξ hv hX hY
    have a1 : wJ (n:=n) (M:=M) b (fun k => Z k+PX k) ≤ 2*wJ (n:=n) (M:=M) b Z+2*wJ (n:=n) (M:=M) b PX :=
      wJ_add_le _ _ _
    have a2 : wJ (n:=n) (M:=M) b Z ≤ ∑ k,Z k^2 := wJ_le_sq hb.le Z
    have m1 := wJ_mono (n:=n) (M:=M) (min_le_left b β) PX
    have m2 := wJ_mono (n:=n) (M:=M) (min_le_left b β) PY
    have hξ2 : ξ^2 ≤ R^2 := by
      have := sq_abs ξ; nlinarith [abs_nonneg ξ]
    have hz : ∑ k,Z k^2 ≤ (1+R^2)*(1+ξ^2)⁻¹*∑ k,Z k^2 := by
      have : 1 ≤ (1+R^2)*(1+ξ^2)⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hq]; linarith
      nlinarith
    have e : C*(1+R^2)*(1+ξ^2)⁻¹*∑ k,Z k^2=C*((1+R^2)*(1+ξ^2)⁻¹*∑ k,Z k^2) := by ring
    have hCz := mul_le_mul_of_nonneg_left hz hC
    have p0 := wJ_nonneg (n:=n) (M:=M) b0 PY
    have p1 := wJ_nonneg (n:=n) (M:=M) b0 PX
    have g1 : wJ (n:=n) (M:=M) b (fun k => Z k+PX k)+wJ (n:=n) (M:=M) b PY ≤
        2*∑ k,Z k^2+2*(wJ b0 PX+wJ b0 PY) := by linarith
    have g2 := mul_le_mul_of_nonneg_left g1 hC
    have g3 : 0 ≤ (1+ξ^2)⁻¹*∑ k,Z k^2 := mul_nonneg (inv_pos.mpr hq).le hZ0
    have g4 := mul_nonneg hC hf
    linarith
  · have hξ' : R<(|ξ|) := lt_of_not_ge hξ
    have hξ2 : R^2 ≤ ξ^2 := by have := sq_abs ξ; nlinarith [abs_nonneg ξ]
    have h4 : 4*S₁^2 ≤ ξ^2 := by nlinarith
    have h := high n M hε hs β σ ξ X Y (fun k => Z k+PX k) PY hβ.le (min_le_right _ _) hσ0 h4 hX hY
    have mX := wJ_mono (n:=n) (M:=M) (min_le_left κ (t/2)) X
    have mY := wJ_mono (n:=n) (M:=M) (min_le_left κ (t/2)) Y
    have a1 : wJ (n:=n) (M:=M) β (fun k => Z k+PX k) ≤ 2*wJ (n:=n) (M:=M) β Z+2*wJ (n:=n) (M:=M) β PX :=
      wJ_add_le _ _ _
    have a2 : wJ (n:=n) (M:=M) β Z ≤ ∑ k,Z k^2 := wJ_le_sq hβ.le Z
    have m1 := wJ_mono (n:=n) (M:=M) (min_le_right b β) PX
    have m2 := wJ_mono (n:=n) (M:=M) (min_le_right b β) PY
    have hξ4 : 4 ≤ ξ^2 := by nlinarith
    have hξ0 : 0<ξ^2 := by linarith
    set w := wJ β (fun k => Z k+PX k)+wJ β PY
    have p0 := wJ_nonneg (n:=n) (M:=M) b0 PY
    have hw : w ≤ 2*∑ k,Z k^2+2*(wJ b0 PX+wJ b0 PY) := by simp only [w]; linarith
    have hw0 : 0 ≤ w := add_nonneg (wJ_nonneg (n:=n) (M:=M) _ _) (wJ_nonneg (n:=n) (M:=M) _ _)
    have i1 : 4/ξ^2 ≤ 1 := by rw [div_le_one hξ0]; exact hξ4
    have i2 : 4/ξ^2 ≤ 8*(1+ξ^2)⁻¹ := by
      rw [div_le_iff₀ hξ0,mul_assoc,inv_mul_eq_div,mul_div_assoc']
      rw [le_div_iff₀ hq]; nlinarith
    have k1 : 4/ξ^2*w ≤ 4/ξ^2*(2*∑ k,Z k^2)+4/ξ^2*(2*(wJ b0 PX+wJ b0 PY)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hw (by positivity)
    have k2 : 4/ξ^2*(2*∑ k,Z k^2) ≤ 8*(1+ξ^2)⁻¹*(2*∑ k,Z k^2) :=
      mul_le_mul_of_nonneg_right i2 (by positivity)
    have k3 : 4/ξ^2*(2*(wJ b0 PX+wJ b0 PY)) ≤ 1*(2*(wJ b0 PX+wJ b0 PY)) :=
      mul_le_mul_of_nonneg_right i1 (by positivity)
    have k4 : 0 ≤ 2*C*(1+R^2)*(1+ξ^2)⁻¹*∑ k,Z k^2 := by positivity
    have k5 : 0 ≤ 2*C*(wJ b0 PX+wJ b0 PY) := by positivity
    have k6 := mul_nonneg hC hf
    linarith

/-- The depth weight of the marked leg. -/
def dW (b : ℝ) : J → ℝ := fun c => mwt b n (EulerSum.jSite c).1.val

theorem depthFace_dW (b : ℝ) : (depthFace (n:=n) (M:=M) b)=diagonal (dW b) := rfl

theorem inner_faceGamma_sum {j : ℕ} (l : Fin j) (v : Ten J j) :
    ⟪legOp (faceGamma (n:=n) (M:=M)) l v,v⟫=∑ a,gJ (a l)*v.ofLp a^2 := by
  rw [faceGamma_diag,tinnerT]
  exact sum_congr rfl fun a _ => by rw [legOp_diag_apply]; simp only [gJ]; ring

/-- **The integrand of the isometry in fibres.** -/
theorem iso_fibre {U : Matrix I I ℝ} (hu : Uᵀ=U) (r : Fin j) {σ : ℝ} (hσ : 0<σ) (d : J → ℝ)
    (Z : Ten J j) (ξ : ℝ) :
    -2*⟪resX (oGen U r σ) (legOp (diagonal d) r Z) ξ,oGen U r σ (resX (oGen U r σ) (legOp (diagonal d) r Z) ξ)⟫-
      2*⟪resY (oGen U r σ) (legOp (diagonal d) r Z) ξ,oGen U r σ (resY (oGen U r σ) (legOp (diagonal d) r Z) ξ)⟫=
    ∑ ρ,oWf r σ ρ*(∑ c,d c^2*fibre r (resX (oGen U r σ) Z ξ) ρ c^2+
      ∑ c,d c^2*fibre r (resY (oGen U r σ) Z ξ) ρ c^2) := by
  obtain ⟨c1,c2⟩ := res_comm (oGen U r σ) (legOp (diagonal d) r) (commute_oGen U r σ _) hσ
    (oGen_diss hu r σ) Z ξ
  rw [← c1,← c2,sub_eq_add_neg,← neg_mul,neg_two_inner_oGen hu,
    neg_two_inner_oGen hu,weighted_fibre,weighted_fibre,← sum_add_distrib]
  exact sum_congr rfl fun ρ _ => by ring

theorem iso_one {U : Matrix I I ℝ} (hu : Uᵀ=U) (r : Fin j) (σ : ℝ) (Z : Ten J j) :
    -2*⟪Z,oGen U r σ Z⟫=∑ ρ,oWf r σ ρ*∑ c,fibre r Z ρ c^2 := by
  rw [neg_two_inner_oGen hu]
  have e : legOp (diagonal fun _ : J => (1:ℝ)) r Z=Z := by
    ext a; rw [legOp_diag_apply]; ring
  have := weighted_fibre r σ (fun _ => 1) Z
  rw [e] at this; rw [this]; simp

theorem norm_legOp_diag_sq (d : J → ℝ) (r : Fin j) (v : Ten J j) :
    ‖legOp (diagonal d) r v‖^2=∑ a,d (a r)^2*v.ofLp a^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun a _ => by rw [legOp_diag_apply,Real.norm_eq_abs,sq_abs]; ring

theorem oW_le (r : Fin j) {σ : ℝ} (hσ : 0 ≤ σ) (v : Ten J j) :
    ∑ a,oW r σ a*v.ofLp a^2 ≤ 2*σ*‖v‖^2+2*∑ l,⟪legOp (faceGamma (n:=n) (M:=M)) l v,v⟫ := by
  simp only [inner_faceGamma_sum]
  rw [EuclideanSpace.norm_sq_eq,mul_sum,sum_comm (s := univ) (t := univ),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [Real.norm_eq_abs,sq_abs,oW,← sum_mul]
  have h : ∑ l : {i // i ≠ r},gJ (a l.1) ≤ ∑ l,gJ (a l) := by
    rw [← Finset.sum_subtype (univ.erase r) (p := fun i => i ≠ r) (fun x => by simp) (fun l => gJ (a l))]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => gJ_nonneg _
  nlinarith [sq_nonneg (v.ofLp a)]

theorem sum_three {ι : Type*} [Fintype ι] (W u v w : ι → ℝ) (C1 C2 C3 q : ℝ) :
    ∑ ρ,W ρ*(C1*u ρ+C2*v ρ+C3*q*w ρ)=C1*∑ ρ,W ρ*u ρ+C2*∑ ρ,W ρ*v ρ+C3*(∑ ρ,W ρ*w ρ)*q := by
  rw [sum_congr rfl (fun ρ _ => show W ρ*(C1*u ρ+C2*v ρ+C3*q*w ρ)=
    C1*(W ρ*u ρ)+C2*(W ρ*v ρ)+C3*(W ρ*w ρ)*q by ring),sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,← sum_mul,← mul_sum]

/-- **le:dir-face, third line** (the core estimate, before the factors `nε`). For `ν,κ>0` there are
`b,η₀>0` and `C`, independent of the number of legs and of the slab, such that on every physical slab
with `n≥2` and `3ε|v⋆-c|≤η₀`, for every marked leg `r`,
`‖(D_κ)_rZ‖²≤C(∑_l‖(Γ_p)_lZ‖²+‖(D_b)_r𝖢_jZ‖²)`. -/
theorem dir_face_third {ν : ℝ} (hν : 0<ν) {κ : ℝ} (hκ : 0<κ) :
    ∃ b>0,∃ η₀>0,∃ C ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (c : ℝ),
      2 ≤ n → (∀ i,|3*ε*(hartreeProfile n M hν zero_le_one hε hs i-c)| ≤ η₀) →
      ∀ {j : ℕ} (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j),
      ‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 ≤
        C*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+
          ‖legOp (depthFace (n:=n) (M:=M) b) r
            (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z)‖^2) := by
  obtain ⟨b0,hb0,η₀,hη₀,C1,hC1,C2,hC2,C3,hC3,comb⟩ := fiber_comb hν hκ
  refine ⟨b0,hb0,η₀,hη₀,C1+C3+C2,by positivity,?_⟩
  intro n M _ ε hε hs c hn hv j r Z
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hu : Uᵀ=U := root_symm hν zero_le_one hε hs
  set G := ∑ l,⟪legOp (faceGamma (n:=n) (M:=M)) l Z,Z⟫
  have hGl : ∀ l,0 ≤ ⟪legOp (faceGamma (n:=n) (M:=M)) l Z,Z⟫ := fun l => by
    rw [inner_faceGamma_sum]; exact sum_nonneg fun a _ => mul_nonneg (gJ_nonneg _) (sq_nonneg _)
  have hG : G=∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2 :=
    sum_congr rfl fun l _ => inner_faceGamma (by omega) l Z
  have hG0 : 0 ≤ G := sum_nonneg fun l _ => hGl l
  set CZ := cSum (energyDriftMatrix U)ᵀ Z
  set Q := ‖legOp (depthFace (n:=n) (M:=M) b0) r CZ‖^2
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have key : ∀ σ,0<σ → σ ≤ 1 → ‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 ≤ (C1+C3)*G+C2*Q+C3*σ*‖Z‖^2 := by
    intro σ hσ hσ1
    set A := oGen U r σ
    have hA := oGen_diss hu r σ
    set K := -2*⟪Z,A Z⟫
    have hK : K ≤ 2*σ*‖Z‖^2+2*G := by
      simp only [K,A]; rw [neg_two_inner_oGen hu]; exact oW_le r hσ.le Z
    have hK0 : 0 ≤ K := by
      have := hA Z; simp only [K]; nlinarith [sq_nonneg ‖Z‖]
    set Dk := legOp (diagonal (dW (n:=n) (M:=M) κ)) r Z
    set Dg := legOp (diagonal fun c : SlabCoord (Site n M) => Real.sqrt (gJ c)) r Z
    set Db := legOp (diagonal (dW (n:=n) (M:=M) b0)) r CZ
    have ik := freq_isometry A hσ hA Dk
    have ig := freq_isometry A hσ hA Dg
    have ib := freq_isometry A hσ hA Db
    have sq : ∀ c,Real.sqrt (gJ (n:=n) (M:=M) c)^2=gJ c := fun c => Real.sq_sqrt (gJ_nonneg c)
    have pt : ∀ ξ,(-2*⟪resX A Dk ξ,A (resX A Dk ξ)⟫-2*⟪resY A Dk ξ,A (resY A Dk ξ)⟫) ≤
        C1*(-2*⟪resX A Dg ξ,A (resX A Dg ξ)⟫-2*⟪resY A Dg ξ,A (resY A Dg ξ)⟫)+
        C2*(-2*⟪resX A Db ξ,A (resX A Db ξ)⟫-2*⟪resY A Db ξ,A (resY A Db ξ)⟫)+(C3*K)*(1+ξ^2)⁻¹ := by
      intro ξ
      simp only [Dk,Dg,Db,A]
      rw [iso_fibre hu r hσ,iso_fibre hu r hσ,iso_fibre hu r hσ]
      simp only [K,A]; rw [iso_one hu r σ Z]
      refine le_of_le_of_eq (sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (oWf_nonneg r hσ.le ρ))
        (sum_three _ _ _ _ C1 C2 C3 _)
      beta_reduce
      have e := fibre_eqs hu r hσ Z ξ ρ
      have h := comb n M hε hs c σ ξ (fibre r (resX (oGen U r σ) Z ξ) ρ) (fibre r (resY (oGen U r σ) Z ξ) ρ)
        (fibre r Z ρ) (fibre r (resX (oGen U r σ) CZ ξ) ρ) (fibre r (resY (oGen U r σ) CZ ξ) ρ)
        hn hσ.le hσ1 hv (fun k => (e k).1) (fun k => (e k).2)
      rw [wJ_sumJ,wJ_sumJ,wJ_sumJ,wJ_sumJ,fJ_eq,fJ_eq] at h
      simp only [sq]
      exact h
    have j1 : Integrable fun ξ => C1*(-2*⟪resX A Dg ξ,A (resX A Dg ξ)⟫-2*⟪resY A Dg ξ,A (resY A Dg ξ)⟫) :=
      ig.1.const_mul C1
    have j2 : Integrable fun ξ => C2*(-2*⟪resX A Db ξ,A (resX A Db ξ)⟫-2*⟪resY A Db ξ,A (resY A Db ξ)⟫) :=
      ib.1.const_mul C2
    have j3 : Integrable fun ξ : ℝ => (C3*K)*(1+ξ^2)⁻¹ := integrable_inv_one_add_sq.const_mul (C3*K)
    have hint := integral_mono ik.1 ((j1.add j2).add j3) pt
    rw [integral_add' (j1.add j2) j3,integral_add' j1 j2,integral_const_mul,integral_const_mul,
      integral_const_mul,ik.2,ig.2,ib.2,integral_univ_inv_one_add_sq] at hint
    have hDg : ‖Dg‖^2 ≤ G := by
      simp only [Dg]; rw [norm_legOp_diag_sq]; simp only [sq]
      rw [← inner_faceGamma_sum]
      exact single_le_sum (fun l _ => hGl l) (mem_univ r)
    have hDk : ‖Dk‖^2=‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 := by rw [depthFace_dW]
    have hDb : ‖Db‖^2=Q := by simp only [Q]; rw [depthFace_dW]
    rw [hDk,hDb] at hint
    have hπ := Real.pi_pos
    have h1 : 2*Real.pi*‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 ≤
        2*Real.pi*(C1*G+C2*Q+C3*(σ*‖Z‖^2+G)) := by
      have a1 := mul_le_mul_of_nonneg_left hDg (show 0 ≤ C1*(2*Real.pi) by positivity)
      have a2 := mul_le_mul_of_nonneg_left hK (show 0 ≤ C3*Real.pi by positivity)
      nlinarith
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    linarith
  apply le_of_forall_pos_le_add
  intro δ hδ
  set N := C3*‖Z‖^2+1
  have hN : 0<N := by positivity
  set σ := min 1 (δ/N)
  have hσ : 0<σ := lt_min one_pos (div_pos hδ hN)
  have h := key σ hσ (min_le_left _ _)
  have hσδ : C3*σ*‖Z‖^2 ≤ δ := by
    have : σ ≤ δ/N := min_le_right _ _
    have h3 : C3*‖Z‖^2*σ ≤ N*(δ/N) := by
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ C3*‖Z‖^2 by positivity)
      nlinarith [div_pos hδ hN]
    rw [mul_div_cancel₀ _ hN.ne'] at h3; linarith
  rw [← hG]
  nlinarith [mul_nonneg hC1 hQ0,mul_nonneg hC3 hQ0,mul_nonneg hC2 hG0]

end
end SlabHeat3D
