import SlabHeat3D.M4QTransfer
import SlabHeat3D.Local203Static

/-!
# M4: the four row approximations of `diag_q`

growing.tex, proof of le:gr-identities: "In this short interval the read one-leg matrices may
be restricted to distance `n^{2/10000}` at cost `e^{C(1+t)-cn^{2/10000}}`". `diag_q` needs
`RowQ` for `𝒞`, `𝒞Cᵀ`, `𝒞⁻¹` and `𝒞⁻¹Cᵀ` (`𝒞` the short chart). Cutting `𝒞`, `𝒞⁻¹` and `Cᵀ`
at the coordinate distance `r` (`cutJ`) and the products at `r+r` (`near_product192`),
`rowq_of_cut` gives all four at the radius `(r+r)+(r+r)`, with common constants `rowAllC` and
`rowAllD` in the three cut errors (`rowq_all`). With `chart_trunc`, `chart_inv_trunc` and
`drift_trunc` the cut errors are `L e^{-tr/2}(2(2(1+2/t)))^3`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

omit [NeZero M] in
theorem near_mono {ι κ : Type} {u : ι → Site n M} {v : κ → Site n M} {r r' : ℕ} (h : r ≤ r')
    {A : Matrix ι κ ℝ} (hA : near192 u v r A) : near192 u v r' A :=
  fun i j far => hA i j (lt_of_le_of_lt h far)

theorem rowq_mono {H : Matrix I I ℝ} {A : G} {r : ℕ} {c δ c' δ' : ℝ} (h : RowQ H A r c δ)
    (hc : c ≤ c') (hδ : δ ≤ δ') : RowQ H A r c' δ' := fun b => by
  obtain ⟨L,nL,h1,h2,h3,h4⟩ := h b
  exact ⟨L,nL,h1.trans hc,h2.trans hc,h3.trans hc,h4.trans hδ⟩

theorem prod_cut_le (A B Ar Br : G) :
    ‖A*B-Ar*Br‖ ≤ ‖A-Ar‖*‖B‖+(‖A‖+‖A-Ar‖)*‖B-Br‖ := by
  have e : A*B-Ar*Br=(A-Ar)*B+Ar*(B-Br) := by rw [sub_mul,mul_sub]; abel
  rw [e]
  have hAr : ‖Ar‖ ≤ ‖A‖+‖A-Ar‖ := by
    have := norm_sub_le A (A-Ar); rw [sub_sub_cancel] at this; linarith
  refine (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) ((l2_opNorm_mul _ _).trans ?_))
  exact mul_le_mul_of_nonneg_right hAr (norm_nonneg _)

theorem chart_inv_trunc {ν : ℝ} (p : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (r : ℕ),
      ‖shortChart (hartreeEnergyRoot n M p zero_le_one a s)⁻¹-
        SlabHeat3D.cutJ (shortChart (hartreeEnergyRoot n M p zero_le_one a s)⁻¹) r‖ ≤
        L*Real.exp (-t*r/2)*(2*(2*(1+1/(t/2)))^3) := by
  obtain ⟨t,ht,L,hL,h⟩ := EulerSum.roots_decay215 p
  refine ⟨t,ht,L,hL,fun n M _ ε a s r => trunc_coord _ ht hL.le ?_ r⟩
  intro x y hxy
  rw [short_chart_entry]
  cases x with
  | inl i => cases y with
    | inl k => simpa [chartEntry,coordDist,coordSite] using (h n M a s i k).2
    | inr k => simp only [chartEntry,abs_zero]; exact mul_nonneg hL.le (Real.exp_pos _).le
  | inr i => cases y with
    | inl k => simp only [chartEntry,abs_zero]; exact mul_nonneg hL.le (Real.exp_pos _).le
    | inr k =>
      have hne : i ≠ k := by
        rintro rfl; simp [coordDist,coordSite,slab_distance_self] at hxy
      simp only [chartEntry,if_neg hne,abs_zero]
      exact mul_nonneg hL.le (Real.exp_pos _).le

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Ct" => (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ

/-- The common cut error of the four cut matrices. -/
def rowAllE (ν eU eI eD : ℝ) : ℝ :=
  max eU eI*driftCost ν 1+(max (forwardCost ν 1) (1+1/ν)+max eU eI)*eD+max eU eI

/-- The common norm constant of the four row approximations. -/
def rowAllC (ν eU eI eD : ℝ) : ℝ :=
  rowC ν (max (forwardCost ν 1) (1+1/ν)*driftCost ν 1) (rowAllE ν eU eI eD) eU

/-- The common error of the four row approximations. -/
def rowAllD (ν eU eI eD : ℝ) : ℝ :=
  (rowAllE ν eU eI eD*forwardCost ν 1+(max (forwardCost ν 1) (1+1/ν)*driftCost ν 1+rowAllE ν eU eI eD)*eU)*(1+1/ν)

include p a s in
/-- **The four row approximations of `diag_q` from the three cuts.** -/
theorem rowq_all (r : ℕ) {eU eI eD : ℝ}
    (hU : ‖shortChart U-SlabHeat3D.cutJ (shortChart U) r‖ ≤ eU)
    (hI : ‖shortChart U⁻¹-SlabHeat3D.cutJ (shortChart U⁻¹) r‖ ≤ eI)
    (hD : ‖Ct-SlabHeat3D.cutJ Ct r‖ ≤ eD) :
    RowQ U (shortChart U) ((r+r)+(r+r)) (rowAllC ν eU eI eD) (rowAllD ν eU eI eD) ∧
    RowQ U (shortChart U*Ct) ((r+r)+(r+r)) (rowAllC ν eU eI eD) (rowAllD ν eU eI eD) ∧
    RowQ U (shortChart U⁻¹) ((r+r)+(r+r)) (rowAllC ν eU eI eD) (rowAllD ν eU eI eD) ∧
    RowQ U (shortChart U⁻¹*Ct) ((r+r)+(r+r)) (rowAllC ν eU eI eD) (rowAllD ν eU eI eD) := by
  set K := max (forwardCost ν 1) (1+1/ν)
  set CD := driftCost ν 1
  have eU0 : 0 ≤ eU := (norm_nonneg _).trans hU
  have eI0 : 0 ≤ eI := (norm_nonneg _).trans hI
  have eD0 : 0 ≤ eD := (norm_nonneg _).trans hD
  have CD1 : 1 ≤ CD := drift_cost_one zero_le_one
  have hCt : ‖Ct‖ ≤ CD := by
    rw [transpose_norm192]
    exact op192 (zero_le_one.trans (drift_cost_one zero_le_one)) (energy_drift_bound p zero_le_one a s)
  have hC : ‖shortChart U‖ ≤ K := (chart_norm192 (n:=n) (M:=M) p a s).trans (le_max_left _ _)
  have hCi : ‖shortChart U⁻¹‖ ≤ K := (chart_inverse_norm192 (n:=n) (M:=M) p a s).trans (le_max_right _ _)
  have K0 : 0 ≤ K := (norm_nonneg _).trans hC
  have eM0 : 0 ≤ max eU eI := le_max_of_le_left eU0
  have KC : K ≤ K*CD := le_mul_of_one_le_right K0 CD1
  have E1 : max eU eI ≤ rowAllE ν eU eI eD := by
    unfold rowAllE
    have : 0 ≤ max eU eI*CD := mul_nonneg eM0 (zero_le_one.trans CD1)
    have : 0 ≤ (K+max eU eI)*eD := mul_nonneg (add_nonneg K0 eM0) eD0
    linarith
  have nCr : near192 site192 site192 (r+r) (SlabHeat3D.cutJ (shortChart U) r) :=
    near_mono (Nat.le_add_right r r) (cutJ_near _ r)
  -- plain matrices
  have plain : ∀ A : G,‖A‖ ≤ K → ‖A-SlabHeat3D.cutJ A r‖ ≤ max eU eI →
      RowQ U A ((r+r)+(r+r)) (rowAllC ν eU eI eD) (rowAllD ν eU eI eD) := fun A hA eA =>
    rowq_of_cut p a s A (SlabHeat3D.cutJ A r) (SlabHeat3D.cutJ (shortChart U) r) (near_mono (Nat.le_add_right r r) (cutJ_near _ r)) nCr
      (hA.trans KC) (eA.trans E1) hU
  -- products with `Cᵀ`
  have prod : ∀ A : G,‖A‖ ≤ K → ‖A-SlabHeat3D.cutJ A r‖ ≤ max eU eI →
      RowQ U (A*Ct) ((r+r)+(r+r)) (rowAllC ν eU eI eD) (rowAllD ν eU eI eD) := fun A hA eA => by
    have hP : ‖A*Ct‖ ≤ K*CD := (l2_opNorm_mul _ _).trans (mul_le_mul hA hCt (norm_nonneg _) K0)
    have eP : ‖A*Ct-SlabHeat3D.cutJ A r*SlabHeat3D.cutJ Ct r‖ ≤ rowAllE ν eU eI eD := by
      refine (prod_cut_le A Ct _ _).trans ?_
      unfold rowAllE
      have h1 : ‖A-SlabHeat3D.cutJ A r‖*‖Ct‖ ≤ max eU eI*CD := mul_le_mul eA hCt (norm_nonneg _) eM0
      have h2 : (‖A‖+‖A-SlabHeat3D.cutJ A r‖)*‖Ct-SlabHeat3D.cutJ Ct r‖ ≤ (K+max eU eI)*eD :=
        mul_le_mul (add_le_add hA eA) hD (norm_nonneg _) (add_nonneg K0 eM0)
      linarith
    exact rowq_of_cut p a s (A*Ct) (SlabHeat3D.cutJ A r*SlabHeat3D.cutJ Ct r) (SlabHeat3D.cutJ (shortChart U) r)
      (near_product192 (cutJ_near _ r) (cutJ_near _ r)) nCr hP eP hU
  exact ⟨plain _ hC (hU.trans (le_max_left _ _)),prod _ hC (hU.trans (le_max_left _ _)),
    plain _ hCi (hI.trans (le_max_right _ _)),prod _ hCi (hI.trans (le_max_right _ _))⟩

/-- The cut error `L e^{-tr/2}(2(2(1+2/t)))^3` of `trunc_coord`. -/
def cutErr (t L : ℝ) (r : ℕ) : ℝ := L*Real.exp (-t*r/2)*(2*(2*(1+1/(t/2)))^3)

theorem cutErr_mono {t t' L L' : ℝ} (ht : 0<t) (htt : t ≤ t') (hL : 0 ≤ L) (hLL : L ≤ L') (r : ℕ) :
    cutErr t' L r ≤ cutErr t L' r := by
  unfold cutErr
  have e1 : Real.exp (-t'*r/2) ≤ Real.exp (-t*r/2) :=
    Real.exp_le_exp.2 (by have : (0:ℝ) ≤ r := r.cast_nonneg; nlinarith)
  have e2 : 1/(t'/2) ≤ 1/(t/2) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have t'0 : 0 ≤ 1/(t'/2) := by have : 0<t' := ht.trans_le htt; positivity
  have e3 : 2*(2*(1+1/(t'/2)))^3 ≤ 2*(2*(1+1/(t/2)))^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num)
  have := mul_le_mul hLL e1 (Real.exp_pos _).le (hL.trans hLL)
  exact mul_le_mul this e3 (by positivity) (mul_nonneg (hL.trans hLL) (Real.exp_pos _).le)

/-- **The four row approximations with exponentially small error** (growing.tex, proof of
le:gr-identities: restriction of the one-leg matrices at the cost `e^{-cr}`): constants
`t,L>0` depending only on `ν`. -/
theorem rowq_exp {ν : ℝ} (p : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (r : ℕ),
      let W := hartreeEnergyRoot n M p zero_le_one a s
      let Cq := (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ
      let e := cutErr t L r
      RowQ W (shortChart W) ((r+r)+(r+r)) (rowAllC ν e e e) (rowAllD ν e e e) ∧
      RowQ W (shortChart W*Cq) ((r+r)+(r+r)) (rowAllC ν e e e) (rowAllD ν e e e) ∧
      RowQ W (shortChart W⁻¹) ((r+r)+(r+r)) (rowAllC ν e e e) (rowAllD ν e e e) ∧
      RowQ W (shortChart W⁻¹*Cq) ((r+r)+(r+r)) (rowAllC ν e e e) (rowAllD ν e e e) := by
  obtain ⟨t1,ht1,L1,hL1,h1⟩ := chart_trunc p
  obtain ⟨t2,ht2,L2,hL2,h2⟩ := chart_inv_trunc p
  obtain ⟨t3,ht3,L3,hL3,h3⟩ := drift_trunc p
  have ht : 0 < min t1 (min t2 t3) := lt_min ht1 (lt_min ht2 ht3)
  refine ⟨min t1 (min t2 t3),ht,max L1 (max L2 L3),lt_max_of_lt_left hL1,fun n M _ ε a s r => ?_⟩
  intro W Cq e
  have m1 := cutErr_mono ht (min_le_left _ _) hL1.le (le_max_left L1 (max L2 L3)) r
  have m2 := cutErr_mono ht ((min_le_right _ _).trans (min_le_left _ _)) hL2.le
    ((le_max_left L2 L3).trans (le_max_right L1 _)) r
  have m3 := cutErr_mono ht ((min_le_right _ _).trans (min_le_right _ _)) hL3.le
    ((le_max_right L2 L3).trans (le_max_right L1 _)) r
  exact rowq_all p a s r ((h1 n M a s r).trans m1) ((h2 n M a s r).trans m2) ((h3 n M a s r).trans m3)

end
end SlabHeat3D.EulerSum
