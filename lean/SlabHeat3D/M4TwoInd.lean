import SlabHeat3D.M4TwoStep

/-!
# M4: le:twoleg along the whole recursion

propagator.tex le:twoleg and growing.tex, proofs of le:gr-coarse and le:gr-identities: "each
two-leg reading at any offset, after an additional harmonic time `h`, costs ... times
`(1+h)^{-1/20}+n^{-1/20}`". Along the recursion `Z_{i,l}` of `recSlab` this is proved level by
level (`rec_twoRd`): the rise step (`twoRd_rise`) reads a new leg through the integrable maximal
entry and two old legs through the time-square of the previous level; the insertion step
(`twoRd_ins`) moves the one-leg factors of `𝒫_j` onto the reading columns. Each level may use
the readings of its predecessors up to the time `Δ=nB+H+τ_max` later, so the window of level
`(i,l)` is `T_*-(i+l+1)Δ`. The constants `twoA` follow the recursion; the first level `Z_{0,0}`
(the face input) is an input here.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The constants of the two-leg readings along the recursion. `c1`, `K` are those of
`level_read`, `Sa=∑|a_ν|`, `X i l` bounds `‖Z_{i,l}‖`. -/
def twoA (A00 ε b0 B Sa nB K c1 : ℝ) (X : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,0 => A00
  | 0,l+1 => abs b0*(B*((4:ℝ)*Sa*twoA A00 ε b0 B Sa nB K c1 X 0 l))
  | i+1,0 => ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i 0*13+Real.sqrt (K*nB)*twoA A00 ε b0 B Sa nB K c1 X i 0))
  | i+1,l+1 => ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i (l+1)*13+Real.sqrt (K*nB)*twoA A00 ε b0 B Sa nB K c1 X i (l+1)))+
      abs b0*(B*(((2*(i+1)+4:ℕ):ℝ)*Sa*twoA A00 ε b0 B Sa nB K c1 X (i+1) l))

theorem twoA_nonneg {A00 ε B Sa c1 : ℝ} (b0 nB K : ℝ) {X : ℕ → ℕ → ℝ} (hA : 0 ≤ A00) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hSa : 0 ≤ Sa) (hc1 : 0 ≤ c1) (hX : ∀ i l,0 ≤ X i l) : ∀ i l,0 ≤ twoA A00 ε b0 B Sa nB K c1 X i l
  | 0,0 => by simp only [twoA]; exact hA
  | 0,l+1 => by
      have := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX 0 l
      simp only [twoA]; positivity
  | i+1,0 => by
      have := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX i 0
      have := hX i 0
      simp only [twoA]; positivity
  | i+1,l+1 => by
      have := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX i (l+1)
      have := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX (i+1) l
      have := hX i (l+1)
      simp only [twoA]; positivity

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **le:twoleg along the recursion.** -/
theorem rec_twoRd (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (hS : ∀ p,permL p S0=S0)
    {C B τmax Tst A00 : ℝ} (hc : 0<C) (hB : 0 ≤ B) (hH : 0 ≤ H) (hτmax : 0 ≤ τmax)
    (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax) (hsc : ∀ i,0 ≤ sc i)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (X : ℕ → ℕ → ℝ) (hX : ∀ i l,∀ u ∈ Icc 0 B,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l u‖ ≤ X i l)
    (hA00 : 0 ≤ A00)
    (hbase : ∀ r ∈ Icc 0 B,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 0 r) (Tst-(n*B+H+τmax)) A00) :
    ∀ i l,∀ r ∈ Icc 0 B,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
      (Tst-((i:ℝ)+l+1)*(n*B+H+τmax))
      (twoA A00 ε b0 B (∑ ν',|a ν'|) (n*B) (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))
        (Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C) X i l) := by
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  set Δ := (n:ℝ)*B+H+τmax
  set K := 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)
  set c1 := Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C
  set Sa := ∑ ν',|a ν'|
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnB : 0 ≤ (n:ℝ)*B := by positivity
  have hΔ : (n:ℝ)*B ≤ Δ := by simp only [Δ]; linarith
  have hSa : 0 ≤ Sa := sum_nonneg fun _ _ => abs_nonneg _
  have hKc := EulerSum.mixed_cost_pos (ν:=ν) hc
  have hc1 : 0 ≤ c1 := by positivity
  have hX0 : ∀ i l,0 ≤ X i l := fun i l => (norm_nonneg _).trans (hX i l 0 ⟨le_rfl,hB⟩)
  have hAn := twoA_nonneg b0 ((n:ℝ)*B) K hA00 hε hB hSa hc1 hX0
  have hZc : ∀ i l,Continuous (Z i l) := fun i l => rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i l
  have hsym : ∀ i l u,SlotSymmetric (Z i l u).ofLp := fun i l u q y =>
    congrArg (fun W => W.ofLp y) (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i l u q)
  -- the insertion step
  have ins : ∀ i l,(∀ u ∈ Icc 0 B,TwoRd hν hε hs (Z i l u) (Tst-((i:ℝ)+l+1)*Δ)
      (twoA A00 ε b0 B Sa (n*B) K c1 X i l)) → ∀ r ∈ Icc 0 B,
      TwoRd hν hε hs (duh ((n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1) (fun u => b0 • grP U H a τ z (2*i+4) (Z i l u)) r)
        (Tst-((i:ℝ)+(l+1:ℕ)+1)*Δ) (abs b0*(B*(((2*i+4:ℕ):ℝ)*Sa*twoA A00 ε b0 B Sa (n*B) K c1 X i l))) := by
    intro i l IH r hr
    refine twoRd_mono hν hε hs le_rfl ?_ (twoRd_ins hν hε hs hn dd hH hτmax hr.1 a τ hτ hτ' z (sc i) b0 (hsc i)
      (Z i l) (hZc i l) fun u hu => twoRd_mono hν hε hs ?_ le_rfl (IH u ⟨hu.1,hu.2.trans hr.2⟩))
    · have := hAn i l
      have : 0 ≤ ((2*i+4:ℕ):ℝ)*Sa*twoA A00 ε b0 B Sa (n*B) K c1 X i l := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.2 this) (abs_nonneg _)
    · have : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hr.2 hnr.le
      push_cast; simp only [Δ] at *; nlinarith
  -- the rise step
  have rise : ∀ i l,(∀ u ∈ Icc 0 B,TwoRd hν hε hs (Z i l u) (Tst-((i:ℝ)+l+1)*Δ)
      (twoA A00 ε b0 B Sa (n*B) K c1 X i l)) → ∀ r ∈ Icc 0 B,
      TwoRd hν hε hs (duh ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-sc (i+1) • 1)
        (fun u => (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) (Z i l u)) r)
        (Tst-(((i+1:ℕ):ℝ)+l+1)*Δ)
        (ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i l*13+Real.sqrt (K*(n*B))*twoA A00 ε b0 B Sa (n*B) K c1 X i l))) := by
    intro i l IH r hr
    have hnr' : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hr.2 hnr.le
    have hT0 : ∀ u ∈ Icc (0:ℝ) (n*r+(Tst-(((i+1:ℕ):ℝ)+l+1)*Δ)),u ∈ Icc 0 Tst := fun u hu => by
      refine ⟨hu.1,hu.2.trans ?_⟩
      have : (0:ℝ) ≤ ((i:ℝ)+l+1)*Δ := by positivity
      push_cast; nlinarith
    refine twoRd_mono hν hε hs le_rfl ?_ (twoRd_rise hν hε hs hn dd (sc (i+1)) hc hr.1 (hsc (i+1)) (hAn i l)
      (fun u hu => decay u (hT0 u hu)) (Z i l) (hZc i l) (hsym i l) (fun u hu => hX i l u ⟨hu.1,hu.2.trans hr.2⟩)
      fun u hu => twoRd_mono hν hε hs ?_ le_rfl (IH u ⟨hu.1,hu.2.trans hr.2⟩))
    · have hP1 := one_le_physRowConst ν
      have hK : 0 ≤ K := by simp only [K]; positivity
      have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnr' hK)
      have := hAn i l
      have : (2*i+3:ℕ) = 2*i+3 := rfl
      gcongr
    · push_cast; nlinarith
  intro i
  induction i with
  | zero =>
      intro l
      induction l with
      | zero => intro r hr; simp only [twoA]; simpa using hbase r hr
      | succ l ihl =>
          intro r hr
          have e : Z 0 (l+1) r=duh ((n:ℝ) • cSum (j:=2*0+4) (D)ᵀ-sc 0 • 1)
              (fun u => b0 • grP U H a τ z (2*0+4) (Z 0 l u)) r := by
            show duh _ (fun u => (if l+1=0 then (fun r => χ r • S0) else 0) u+_) r=_
            simp
            rfl
          rw [e]
          have := ins 0 l ihl r hr
          simp only [twoA]
          push_cast at this ⊢
          exact this
  | succ i ihi =>
      intro l
      induction l with
      | zero =>
          intro r hr
          have := rise i 0 (ihi 0) r hr
          simp only [twoA]
          exact this
      | succ l ihl =>
          intro r hr
          have e : Z (i+1) (l+1) r=duh ((n:ℝ) • cSum (j:=2*i+3+3) (D)ᵀ-sc (i+1) • 1)
                (fun u => (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) (Z i (l+1) u)) r+
              duh ((n:ℝ) • cSum (j:=2*(i+1)+4) (D)ᵀ-sc (i+1) • 1)
                (fun u => b0 • grP U H a τ z (2*(i+1)+4) (Z (i+1) l u)) r :=
            duh_add _ ((((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)).continuous.comp (hZc i (l+1)))
              (((grP U H a τ z (2*(i+1)+4)).continuous.comp (hZc (i+1) l)).const_smul b0) r
          rw [e]
          have h1 := rise i (l+1) (ihi (l+1)) r hr
          have h2 := ins (i+1) l ihl r hr
          simp only [twoA]
          refine twoRd_add hν hε hs (twoRd_mono hν hε hs (le_of_eq ?_) le_rfl h1)
            (twoRd_mono hν hε hs (le_of_eq ?_) le_rfl h2)
          · push_cast; ring
          · push_cast; ring

/-- **le:twoleg along the recursion with the face source** `S_0=nε𝖱_2G` (technical.tex, the
recursion: source `nεχ𝖱_2O_2^{-1}F`): the first level is the first rise of `χG`. -/
theorem rec_twoRd_face (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ) (G : Ten J 2) (hG : SlotSymmetric G.ofLp)
    {C B τmax Tst Cχ : ℝ} (hc : 0<C) (hB : 0 ≤ B) (hH : 0 ≤ H) (hτmax : 0 ≤ τmax)
    (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax) (hsc : ∀ i,0 ≤ sc i)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hχb : ∀ u ∈ Icc 0 B,|χ u| ≤ Cχ)
    (X : ℕ → ℕ → ℝ) (hX : ∀ i l,∀ u ∈ Icc 0 B,
      ‖recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i l u‖ ≤ X i l) :
    ∀ i l,∀ r ∈ Icc 0 B,TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i l r)
      (Tst-((i:ℝ)+l+1)*(n*B+H+τmax))
      (twoA (ε*(2*(Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C*(Cχ*‖G‖)*13))) ε b0 B (∑ ν',|a ν'|) (n*B)
        (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))
        (Real.sqrt (physRowConst ν^3)*EulerSum.mixedCost44 ν C) X i l) := by
  set L := ((n:ℝ)*ε) • riseL U⁻¹ 1
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hCχ : 0 ≤ Cχ := (abs_nonneg _).trans (hχb 0 ⟨le_rfl,hB⟩)
  have hKc := EulerSum.mixed_cost_pos (ν:=ν) hc
  have hS : ∀ p,permL p (L G)=L G := fun p => by
    simp only [L,ContinuousLinearMap.smul_apply,map_smul,permL_rise]
  refine rec_twoRd hν hε hs hn dd b0 H sc a τ z hχ (L G) hS hc hB hH hτmax hτ hτ' hsc decay X hX
    (by positivity) fun r hr => ?_
  have e : recSlab U U⁻¹ ε b0 H sc a τ z χ (L G) 0 0 r=
      duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sc 0 • 1) (fun u => L (χ u • G)) r := by
    show duh _ (fun u => (if (0:ℕ)=0 then (fun r => χ r • L G) else 0) u) r=_
    simp only [if_true,map_smul]
  rw [e]
  have hnB : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hr.2 hnr.le
  exact twoRd_rise_one hν hε hs hn dd (sc 0) hc hr.1 (hsc 0)
    (fun u hu => decay u ⟨hu.1,hu.2.trans (by linarith)⟩) (fun u => χ u • G) (hχ.smul continuous_const)
    (fun u q t => by
      show χ u * G.ofLp (slotPerm q t)=χ u * G.ofLp t
      rw [hG q t])
    (fun u hu => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hχb u ⟨hu.1,hu.2.trans hr.2⟩) (norm_nonneg _))

end

end SlabHeat3D
