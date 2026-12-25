import SlabHeat3D.M4WeightLocS

/-!
# M4, le:dir-return: the local part of the slab weight, assembled

`symA=symAL+n^{-1}∑hcorr` (`symA_split`), where `symAL=∑ realMat U E O` is the local part. With the roots
and the drift local at one rate (`roots_loc`), the local weight
`S_{loc}=sym(1+τ(symAL-C_nH_b+δ_b(B^h)^TB^h))` has exponential row and column sums with an explicit constant
(`sloc_cloc`), and so the physical coefficients of its rows decay (`sloc_phys`): this is the hypothesis
`hSloc` of `src_work_S` and `desc_rec_all_S` for `S_{loc}`.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem rloc_rate {X : Type*} [Fintype X] {d : X → X → ℝ} (hd : ∀ i j,0 ≤ d i j) {A : Matrix X X ℝ} {μ μ' κ : ℝ}
    (h : μ' ≤ μ) (hA : RLoc d A μ κ) : RLoc d A μ' κ := by
  have e : ∀ i j,|A i j| *Real.exp (μ'*d i j) ≤ |A i j| *Real.exp (μ*d i j) := fun i j =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (hd i j))) (abs_nonneg _)
  exact ⟨fun i => (sum_le_sum fun j _ => e i j).trans (hA.1 i),fun j => (sum_le_sum fun i _ => e i j).trans (hA.2 j)⟩

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The local part of `symA`. -/
def symAL {ι : Type} (U : Matrix I I ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (fE fO : ι → ℤ → Face M → ℝ)
    (t : ℝ) : Matrix J J ℝ :=
  ∑ i ∈ S,realMat U (midK n (fun x => c i (t,x)) (fE i)) (midK n (fun x => d i (t,x)) (fO i))

theorem symA_split {ι : Type} (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ)
    (fE fO : ι → ℤ → Face M → ℝ) (t : ℝ) :
    symA U ν S c d fE fO t=symAL U S c d fE fO t+(1/(n:ℝ)) • ∑ i ∈ S,hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i) := by
  rw [symA,symAL,sum_add_distrib,smul_sum]

/-- **The roots and the drift are local at one rate**, uniformly in the slab. -/
theorem roots_loc {ν : ℝ} (hν : 0<ν) :
    ∃ μ>0,∃ κ ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      SLoc (hartreeEnergyRoot n M hν zero_le_one hε hs) μ κ ∧
      CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 0 0 0) μ κ ∧
      CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ 0 0 1) μ κ ∧
      CLoc (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ μ κ := by
  obtain ⟨μ1,hμ1,κ1,hκ1,h1⟩ := root_cloc hν
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  obtain ⟨μ,hμd⟩ : ∃ μ,μ=min μ1 (t/2) := ⟨_,rfl⟩
  have hμ : 0<μ := hμd ▸ lt_min hμ1 (by positivity)
  have hμt : μ<t := (hμd ▸ min_le_right _ _ : μ ≤ t/2).trans_lt (by linarith)
  have hμ1' : μ ≤ μ1 := hμd ▸ min_le_left _ _
  have hts : 0<t-μ := by linarith
  obtain ⟨κU,hκUd⟩ : ∃ κU,κU=L*(2*(1+1/(t-μ)))^3 := ⟨_,rfl⟩
  have hκU : 0 ≤ κU := by rw [hκUd]; positivity
  refine ⟨μ,hμ,max κU κ1,le_max_of_le_left hκU,?_⟩
  intro n M _ ε hε hs
  have hcd : ∀ a b : SlabCoord (Site n M),0 ≤ coordDist (n:=n) (M:=M) a b := fun a b => coordDist_nonneg a b
  obtain ⟨a1,a2,_,a4⟩ := h1 n M hε hs
  refine ⟨rloc_mono (hκUd ▸ sloc_of_entry hL.le hμt fun i k => ?_) (le_max_left _ _),
    rloc_mono (rloc_rate hcd hμ1' a1) (le_max_right _ _),
    rloc_mono (rloc_rate hcd hμ1' a2) (le_max_right _ _),
    rloc_mono (rloc_rate hcd hμ1' a4) (le_max_right _ _)⟩
  have := (hdec n M hε hs i k).1
  rwa [neg_mul] at this

/-- The constant of the local weight. -/
def slocK (μ κU κB Cc A K τ Cn δb : ℝ) (R q h N : ℕ) : ℝ :=
  1+|τ| *(N*(2*(κU*(Cc*(A*Real.exp (3*(2*μ)*R))*(2*(1+1/(2*μ-μ)))^3)*κU+
      κU*(Cc*(A*Real.exp (3*(2*μ)*R))*(2*(1+1/(2*μ-μ)))^3)+
      κU*κU*(Cc*(A*Real.exp (3*(2*μ)*R))*(2*(1+1/(2*μ-μ)))^3)))+
    |Cn| *∑ l ∈ range q,K*(2*κB^(2*l+1))+|δb| *(κB^h*κB^h))

theorem slocK_nonneg {μ κU κB Cc A K τ Cn δb : ℝ} (hμ : 0<μ) (hU : 0 ≤ κU) (hB : 0 ≤ κB) (hCc : 0 ≤ Cc)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (R q h N : ℕ) : 0 ≤ slocK μ κU κB Cc A K τ Cn δb R q h N := by
  have : 0<2*μ-μ := by linarith
  unfold slocK; positivity

/-- **The local weight has exponential row and column sums.** -/
theorem sloc_cloc {ι : Type} {U : Matrix I I ℝ} {B : Matrix J J ℝ} {μ κU κB Cc A K τ Cn δb : ℝ} (hμ : 0<μ)
    (hU : SLoc U μ κU) (hB : CLoc B μ κB) (hκU : 0 ≤ κU) (hκB : 0 ≤ κB) (hCc : 0 ≤ Cc) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (fE fO : ι → ℤ → Face M → ℝ) (t : ℝ) {R : ℕ}
    (hc : ∀ i ∈ S,∀ x,0 ≤ x → x ≤ 1 → |c i (t,x)| ≤ Cc ∧ |d i (t,x)| ≤ Cc)
    (hf : ∀ i ∈ S,KLoc R A (fE i) ∧ KLoc R A (fO i)) (Hb : Matrix J J ℝ) (q : ℕ) (cb : ℕ → ℝ)
    (hcb : ∀ l,|cb l| ≤ K) (hHb : Hb=∑ l ∈ range q,cb l • faceHM B l) (h : ℕ) :
    CLoc ((1/2:ℝ) • ((1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • ((B^h)ᵀ*B^h)))+
      (1+τ • (symAL U S c d fE fO t-Cn • Hb+δb • ((B^h)ᵀ*B^h)))ᵀ)) μ (slocK μ κU κB Cc A K τ Cn δb R q h S.card) := by
  refine cloc_sym ?_
  set κM := Cc*(A*Real.exp (3*(2*μ)*R))*(2*(1+1/(2*μ-μ)))^3
  have h2 : 0<2*μ-μ := by linarith
  have hκM : 0 ≤ κM := by positivity
  have hR : ∀ i ∈ S,CLoc (realMat U (midK n (fun x => c i (t,x)) (fE i)) (midK n (fun x => d i (t,x)) (fO i))) μ
      (2*(κU*κM*κU+κU*κM+κU*κU*κM)) := fun i hi =>
    realMat_cloc hμ.le hU (midK_sloc hμ hCc hA (fun x h0 h1 => (hc i hi x h0 h1).1) (hf i hi).1)
      (midK_sloc hμ hCc hA (fun x h0 h1 => (hc i hi x h0 h1).2) (hf i hi).2) hκU hκM hκM
  have hA' : CLoc (symAL U S c d fE fO t) μ (S.card*(2*(κU*κM*κU+κU*κM+κU*κU*κM))) := by
    have := rloc_sum S hR
    rwa [sum_const,nsmul_eq_mul] at this
  have hH : CLoc Hb μ (∑ l ∈ range q,K*(2*κB^(2*l+1))) := hHb ▸ faceH_cloc hμ.le hB hκB q cb hcb
  have hP : CLoc ((B^h)ᵀ*B^h) μ (κB^h*κB^h) :=
    cloc_mul hμ.le (cloc_transpose (cloc_pow hμ.le hB hκB h)) (cloc_pow hμ.le hB hκB h) (pow_nonneg hκB h)
      (pow_nonneg hκB h)
  have := rloc_add (cloc_one (n:=n) (M:=M) μ) (rloc_smul τ (rloc_add (rloc_sub hA' (rloc_smul Cn hH)) (rloc_smul δb hP)))
  refine rloc_mono this (le_of_eq ?_)
  unfold slocK; ring

/-- **The physical coefficients of the local weight** (`hSloc`). -/
theorem sloc_phys {U : Matrix I I ℝ} {Sw : Matrix J J ℝ} {μ κ κS : ℝ} (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) (hκS : 0 ≤ κS)
    (hΨ : CLoc (fromBlocks U⁻¹ 0 0 0) μ κ) (hΦ : CLoc (fromBlocks Uᵀ 0 0 1) μ κ) (hS : CLoc Sw μ κS)
    (i : I) (q : Bool) (l : I) :
    |physCoef U (Swᵀ *ᵥ energyPositionRow U⁻¹ i) q l| ≤ κ*κS*κ*Real.exp (-(μ*slabDistance i l)) :=
  phys_loc U hμ hΨ hS hΦ hκ hκS hκ i q l

end
end SlabHeat3D
