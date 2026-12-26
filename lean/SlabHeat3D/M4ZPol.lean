import SlabHeat3D.M4TrialSlab
import SlabHeat3D.M4PolGrade
import SlabHeat3D.M4ObsNorm
import SlabHeat3D.M4WeightCont
import SlabHeat3D.M4DFRead

/-!
# M4: the trial polynomial `Z_pol`

technical.tex, "To return to the microscopic equation write `Z_{\rm pol}=\sum_iO_{j_i}Z_i\in W`".
Level `i` (`j_i=2i+4`) enters through `gradeL m (i+1)`, the slot observable of its tensor as an
element of the test space `V_{2(m+1)}`. Then `Z_pol` is differentiable with derivative
`∑_iO_{j_i}Z_i'` (`zPol_hasDerivAt`), vanishes at `r=0` (`zPol_zero`) and lies in `W` when the
levels stay two grades below the top (`zPol_W`).
-/

namespace SlabHeat3D
open Finset FiniteMin Matrix Tensor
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
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "PW" => projW (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- The grade of a tensor of degree `2k+2` as a continuous linear map into `V_{2(m+1)}`
(zero if `k>m`). -/
def gradeL (m k : ℕ) : Ten J (2*k+2) →L[ℝ] PS (2*(m+1)) :=
  if hk : k ≤ m then LinearMap.toContinuousLinearMap
    { toFun := fun Z => gradePS hε hs m k hk Z.ofLp
      map_add' := fun Z W => Subtype.ext (by
        simp only [gradePS,WithLp.ofLp_add,Submodule.coe_add]
        rw [slot_observable_add]; rfl)
      map_smul' := fun c Z => Subtype.ext (by
        simp only [gradePS,WithLp.ofLp_smul,RingHom.id_apply,Submodule.coe_smul]
        rw [slot_observable_scale]; rfl) }
  else 0

theorem gradeL_coe {m k : ℕ} (hk : k ≤ m) (Z : Ten J (2*k+2)) :
    ((gradeL hε hs m k Z : PS (2*(m+1))) : H)=(O (U) Z.ofLp).val := by
  unfold gradeL; rw [dif_pos hk]; rfl

/-- `Z_pol(r)=∑_{i≤m'}O_{j_i}Z_i(r)`. -/
def zPol (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ)
    (C : Matrix J J ℝ) (P m mm : ℕ) (r : ℝ) : PS (2*(m+1)) :=
  ∑ i ∈ range (mm+1),gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i r)

/-- `Z_pol'(r)=∑_{i≤m'}O_{j_i}Z_i'(r)`. -/
def zPol' (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (χ : ℝ → ℝ)
    (C : Matrix J J ℝ) (P m mm : ℕ) (r : ℝ) : PS (2*(m+1)) :=
  ∑ i ∈ range (mm+1),gradeL hε hs m (i+1) (dTTr hε hs b0 Hh sc a τ z χ C P r i)

theorem zTTr_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (C : Matrix J J ℝ) (P i : ℕ) :
    Continuous fun r => zTTr hε hs b0 Hh sc a τ z χ C P i r :=
  slabSum_cont one_pos hε hs b0 Hh sc a τ z hχ _ P i

theorem dTTr_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (C : Matrix J J ℝ) (P : ℕ) :
    ∀ i,Continuous fun r => dTTr hε hs b0 Hh sc a τ z χ C P r i := by
  have hy : ∀ i,Continuous fun r => yTTr hε hs b0 Hh sc a τ z χ C P i r := fun i => by
    have hz := zTTr_cont hε hs b0 Hh sc a τ z hχ C P i
    have hr : Continuous fun r => recSlab (U) (U)⁻¹ ε b0 Hh sc a τ z χ (src0Tr hε hs C) i P r :=
      rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i P
    unfold yTTr
    exact (((cSum (D)ᵀ).continuous.comp hz).const_smul _ |>.sub (hz.const_smul _)).add
      (((grP (U) Hh a τ z (2*i+4)).continuous.comp (hz.sub hr)).const_smul _)
  intro i
  rcases i with _|i
  · exact (hy 0).add (hχ.smul continuous_const)
  · exact (hy (i+1)).add (((riseL (U)⁻¹ (2*i+3)).continuous.comp (zTTr_cont hε hs b0 Hh sc a τ z hχ C P i)).const_smul _)

theorem zPol'_cont (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (C : Matrix J J ℝ) (P m mm : ℕ) :
    Continuous (zPol' hε hs b0 Hh sc a τ z χ C P m mm) := by
  unfold zPol'
  exact continuous_finset_sum _ fun i _ => (gradeL hε hs m (i+1)).continuous.comp
    (dTTr_cont hε hs b0 Hh sc a τ z hχ C P i)

theorem zPol_hasDerivAt (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P m mm : ℕ) (r : ℝ) :
    HasDerivAt (zPol hε hs b0 Hh sc a τ z χ C P m mm) (zPol' hε hs b0 Hh sc a τ z χ C P m mm r) r := by
  unfold zPol zPol'
  have h : ∀ i ∈ range (mm+1),HasDerivAt (fun u => gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i u))
      (gradeL hε hs m (i+1) (dTTr hε hs b0 Hh sc a τ z χ C P r i)) r := fun i _ =>
    (gradeL hε hs m (i+1)).hasFDerivAt.comp_hasDerivAt r (dTTr_deriv hε hs b0 Hh sc a τ z χ C hχ P i r)
  have := HasDerivAt.sum h
  convert this using 1; funext u; simp

theorem zPol_zero (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (P m mm : ℕ) :
    zPol hε hs b0 Hh sc a τ z χ C P m mm 0=0 := by
  unfold zPol
  refine sum_eq_zero fun i _ => ?_
  have : zTTr hε hs b0 Hh sc a τ z χ C P i 0=0 := by unfold zTTr slabSum; simp [rec_slab_zero]
  rw [this,map_zero]

/-- A level is a true grade: `Π_l(O_{j_i}Z)=𝟏_{l=i+2}O_{j_i}Z`. -/
theorem grV_gradeL {m k : ℕ} (hk : k ≤ m) (Z : Ten J (2*k+2)) (l : Fin (m+2)) :
    GR m l (gradeL hε hs m k Z)=if (l:ℕ)=k+1 then gradeL hε hs m k Z else 0 := by
  refine grV_of_grade one_pos zero_le_one hε m (l:=k+1) _ ?_ (by omega) l
  rw [gradeL_coe hε hs hk]
  simpa using (O (U) Z.ofLp).property

theorem projW_gradeL {m k : ℕ} (hk1 : 1 ≤ k) (hk : k+1 ≤ m) (Z : Ten J (2*k+2)) :
    PW m (gradeL hε hs m k Z)=gradeL hε hs m k Z := by
  simp only [projW,gradeProj,ContinuousLinearMap.coe_sum',Finset.sum_apply]
  have e : ∀ l ∈ Finset.univ.filter (fun i : Fin (m+2) => 2 ≤ (i:ℕ) ∧ (i:ℕ) ≤ m),
      GR m l (gradeL hε hs m k Z)=if l=⟨k+1,by omega⟩ then gradeL hε hs m k Z else 0 := fun l _ => by
    rw [grV_gradeL hε hs (by omega) Z l]
    congr 1; exact propext ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
  rw [sum_congr rfl e,sum_ite_eq']
  rw [if_pos (by simp; omega)]

/-- **`Z_pol∈W`** when the levels stay two grades below the top. -/
theorem zPol_W (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (P m mm : ℕ) (hmm : mm+2 ≤ m) (r : ℝ) :
    PW m (zPol hε hs b0 Hh sc a τ z χ C P m mm r)=zPol hε hs b0 Hh sc a τ z χ C P m mm r := by
  unfold zPol; rw [map_sum]
  exact sum_congr rfl fun i hi => projW_gradeL hε hs (by omega) (by have := mem_range.1 hi; omega) _

local notation "LAM" => lamV (n:=n) (M:=M) one_pos zero_le_one hε

theorem lam_gradeL {m k : ℕ} (hk : k ≤ m) (c : ℝ) (Z : Ten J (2*k+2)) :
    LAM m c (gradeL hε hs m k Z)=Real.exp (c*((k+1:ℕ):ℝ)) • gradeL hε hs m k Z := by
  simp only [lamV,gradeWeight,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.coe_smul',
    Pi.smul_apply]
  have e : ∀ l : Fin (m+2),Real.exp (c*(l:ℕ)) • GR m l (gradeL hε hs m k Z)=
      if l=⟨k+1,by omega⟩ then Real.exp (c*((k+1:ℕ):ℝ)) • gradeL hε hs m k Z else 0 := fun l => by
    rw [grV_gradeL hε hs hk Z l]
    by_cases h : (l:ℕ)=k+1
    · rw [if_pos h,if_pos (Fin.ext h),h]
    · rw [if_neg h,if_neg (fun e => h (by rw [e])),smul_zero]
  rw [Finset.sum_congr rfl fun l _ => e l,Finset.sum_ite_eq']; simp

theorem geom_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ i ∈ range N,q^(i+2) ≤ 1/(1-q) := by
  have h1 : ∑ i ∈ range N,q^(i+2) ≤ ∑ i ∈ range N,q^i :=
    sum_le_sum fun i _ => pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have h2 : ∑ i ∈ range N,q^i=(1-q^N)/(1-q) := by
    rw [geom_sum_eq hq1.ne,← neg_div_neg_eq]; ring_nf
  rw [h2] at h1
  refine h1.trans (div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (by linarith))

set_option maxHeartbeats 1000000 in
/-- **The weighted norm of `Z_pol` is read from the tensor energy.** For `e^{3c}\le(1+ξ)^2`,
`‖Z_pol‖_+^2\le\frac{1+ρ}{1-e^{-c}}\sum_i(1+ξ)^{2i+4}‖\sqrt{j_i!}Z_i‖^2`. -/
theorem lam_zPol_sq_le (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (P m mm : ℕ) (hmm : mm+1 ≤ m) {c ξ ρ : ℝ} (hc : 0<c) (hξ : 0 ≤ ξ)
    (hcξ : Real.exp (3*c) ≤ (1+ξ)^2)
    (rg : ℕ → ℝ) (Og : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] (Ph → ℂ))
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (hD : ∀ k,k ≤ mm+1 → DiagonalGradeEstimate (U) 1 1 ε (rg k) (Og k) (Eg k) (Qg k))
    (hρ0 : ∀ k,0 ≤ ε*rg k) (hρ : ∀ k,ε*rg k ≤ ρ) (hχ : Continuous χ) (r : ℝ) :
    ‖LAM m c (zPol hε hs b0 Hh sc a τ z χ C P m mm r)‖^2 ≤
      (1+ρ)/(1-Real.exp (-c))*∑ i ∈ range (mm+1),(1+ξ)^(2*i+4)*
        ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖^2 := by
  set Zt : ℕ → ℝ := fun i => ‖facW i • zTTr hε hs b0 Hh sc a τ z χ C P i r‖ with hZt
  set q : ℝ := Real.exp (-c) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hρ00 : 0 ≤ ρ := (hρ0 0).trans (hρ 0)
  -- each level
  have hw : ∀ i ∈ range (mm+1),‖gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖ ≤
      Real.sqrt (1+ρ)*Zt i := by
    intro i hi
    have hk : i+1 ≤ m := by have := mem_range.1 hi; omega
    have hnorm : ‖gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i r)‖=
        ‖(O (U) (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp).val‖ := by
      rw [← gradeL_coe hε hs hk]; rfl
    have hsym := sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)
    have h1 := slotObs_norm_sq_le one_pos zero_le_one hε (i:=i+1) (hD (i+1) (by have := mem_range.1 hi; omega)) (hρ0 (i+1)) hsym
    have hsq : ∑ t,(zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp t^2=‖zTTr hε hs b0 Hh sc a τ z χ C P i r‖^2 := by
      rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_congr rfl fun t _ => by rw [Real.norm_eq_abs,sq_abs]
    have hZ2 : Zt i^2=((2*i+4).factorial:ℝ)*‖zTTr hε hs b0 Hh sc a τ z χ C P i r‖^2 := by
      rw [hZt]; simp only; rw [norm_smul,mul_pow,Real.norm_of_nonneg (facW_pos i).le]
      unfold facW; rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    have h2 : ‖(O (U) (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp).val‖^2 ≤ (Real.sqrt (1+ρ)*Zt i)^2 := by
      rw [mul_pow,Real.sq_sqrt (by linarith),hZ2]
      have e : 2*(i+1)+2=2*i+4 := by ring
      refine h1.trans ?_
      have hsq' : ∑ t,(zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp t^2=‖zTTr hε hs b0 Hh sc a τ z χ C P i r‖^2 := hsq
      rw [show ((2*(i+1)+2).factorial:ℝ)=((2*i+4).factorial:ℝ) by rw [e]]
      erw [hsq']
      have := mul_le_mul_of_nonneg_left (show 1+ε*rg (i+1) ≤ 1+ρ by linarith [hρ (i+1)])
        (mul_nonneg (Nat.cast_nonneg ((2*i+4).factorial)) (sq_nonneg ‖zTTr hε hs b0 Hh sc a τ z χ C P i r‖))
      nlinarith
    rw [hnorm]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  -- the sum
  have hL : LAM m c (zPol hε hs b0 Hh sc a τ z χ C P m mm r)=∑ i ∈ range (mm+1),
      Real.exp (c*((i+1+1:ℕ):ℝ)) • gradeL hε hs m (i+1) (zTTr hε hs b0 Hh sc a τ z χ C P i r) := by
    unfold zPol; rw [map_sum]
    exact sum_congr rfl fun i hi => lam_gradeL hε hs (by have := mem_range.1 hi; omega) c _
  have hT : ‖LAM m c (zPol hε hs b0 Hh sc a τ z χ C P m mm r)‖ ≤
      ∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*(Real.sqrt (1+ρ)*Zt i) := by
    rw [hL]; refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hw i hi) (Real.exp_pos _).le
  have hT0 : 0 ≤ ∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*(Real.sqrt (1+ρ)*Zt i) :=
    sum_nonneg fun i _ => by have : 0 ≤ Zt i := norm_nonneg _; positivity
  -- Cauchy–Schwarz with the weights `e^{-c(i+2)}`
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (range (mm+1)) (fun i => Real.exp (-c*((i+2:ℕ):ℝ)/2))
    (fun i => Real.exp (3*c*((i+2:ℕ):ℝ)/2)*(Real.sqrt (1+ρ)*Zt i))
  have e1 : ∀ i : ℕ,Real.exp (-c*((i+2:ℕ):ℝ)/2)*(Real.exp (3*c*((i+2:ℕ):ℝ)/2)*(Real.sqrt (1+ρ)*Zt i))=
      Real.exp (c*((i+2:ℕ):ℝ))*(Real.sqrt (1+ρ)*Zt i) := fun i => by
    rw [← mul_assoc,← Real.exp_add]; ring_nf
  have e2 : ∀ i : ℕ,Real.exp (-c*((i+2:ℕ):ℝ)/2)^2=q^(i+2) := fun i => by
    rw [← Real.exp_nat_mul,hq,← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : ∀ i : ℕ,(Real.exp (3*c*((i+2:ℕ):ℝ)/2)*(Real.sqrt (1+ρ)*Zt i))^2 ≤
      (1+ρ)*((1+ξ)^(2*i+4)*Zt i^2) := fun i => by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith)]
    have h3 : Real.exp (3*c*((i+2:ℕ):ℝ)/2)^2 ≤ (1+ξ)^(2*i+4) := by
      have e : Real.exp (3*c*((i+2:ℕ):ℝ)/2)^2=(Real.exp (3*c))^(i+2) := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; push_cast; ring_nf
      rw [e,show 2*i+4=2*(i+2) by ring,pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hcξ _
    have := mul_le_mul_of_nonneg_right h3 (mul_nonneg (by linarith : (0:ℝ) ≤ 1+ρ) (sq_nonneg (Zt i)))
    nlinarith
  simp only [e1,e2] at hCS
  have hG := geom_shift_le hq0 hq1 (mm+1)
  have hS : 0 ≤ ∑ i ∈ range (mm+1),(Real.exp (3*c*((i+2:ℕ):ℝ)/2)*(Real.sqrt (1+ρ)*Zt i))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : ∑ i ∈ range (mm+1),(Real.exp (3*c*((i+2:ℕ):ℝ)/2)*(Real.sqrt (1+ρ)*Zt i))^2 ≤
      (1+ρ)*∑ i ∈ range (mm+1),(1+ξ)^(2*i+4)*Zt i^2 := by
    rw [mul_sum]; exact sum_le_sum fun i _ => e3 i
  calc ‖LAM m c (zPol hε hs b0 Hh sc a τ z χ C P m mm r)‖^2
      ≤ (∑ i ∈ range (mm+1),Real.exp (c*((i+2:ℕ):ℝ))*(Real.sqrt (1+ρ)*Zt i))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hT 2
    _ ≤ (∑ i ∈ range (mm+1),q^(i+2))*∑ i ∈ range (mm+1),(Real.exp (3*c*((i+2:ℕ):ℝ)/2)*(Real.sqrt (1+ρ)*Zt i))^2 :=
        hCS
    _ ≤ (1/(1-q))*((1+ρ)*∑ i ∈ range (mm+1),(1+ξ)^(2*i+4)*Zt i^2) :=
        mul_le_mul hG hS2 hS (by have := sub_pos.2 hq1; positivity)
    _ = _ := by rw [hZt]; ring

end
end SlabHeat3D
