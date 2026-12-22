import SlabHeat3D.M4ReadAdj
import SlabHeat3D.M4ReadThreeSlab

/-!
# M4: le:gr-read (iii) for the adjoint propagation, on the slab

growing.tex, proof of le:gr-read (iii): "The adjoint is expanded in the same
order." For the leg set `L` and pairs `S⊂L` (for (iv): the legs outside `I`
and the pairs among them, i.e. `V_{j-3}` with the legs of `I` as extra
labels), the read slots `J⊂L`:

* `drift_pos_row` — `C a_i=-b_i`: the inserted columns of the adjoint
  difference are physical (`drift_position_sign`);
* `slab_entry_adj` — `|e·U(t)c|≤Cϱ(t)` for the adjoint propagation of a
  reading column, by duality `e·e^{tC^T}c=e^{tC}e·c` and `mixed_forward_bound`;
* `slab_gr_read_three_adj` — `∫_0^h‖D_JV(t)^*g‖²dt≤2K_v²·(i)‖g‖²+2h(K_b‖g‖·13K_r)²`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem flowMat_transpose {σ : Type*} [Fintype σ] [DecidableEq σ] (X : Matrix σ σ ℝ) (t : ℝ) :
    (flowMat X t)ᵀ=flowMat Xᵀ t := by
  ext a b
  have h := mflow_dual X t (Pi.single a 1) (Pi.single b 1)
  simp only [dotProduct_single,single_dotProduct,mul_one,one_mul] at h
  simpa [flowMat] using h

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "A" => (energyDriftMatrix U)ᵀ
local notation "aP" => fun i => energyPositionRow U⁻¹ i

/-- **`C a_i=-b_i`.** -/
theorem drift_pos_row (l : I) : (A).transpose.mulVec (energyPositionRow U⁻¹ l)=-siteReadingRow U⁻¹ true l := by
  rw [transpose_transpose,← position_site_row]
  exact drift_position_sign hν zero_le_one hε hs l

/-- **An entry of the adjoint propagation between two physical columns.** -/
theorem slab_entry_adj {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (q p : Bool) (τ : I → Option I) (l i : I) :
    |siteReadingRow U⁻¹ q l ⬝ᵥ mflow (energyDriftMatrix U)ᵀ t (offCol U p τ i)| ≤
      EulerSum.mixedCost44 ν C*markDecay t := by
  rw [← mflow_dual,dotProduct_comm]
  have hm := slab_entry_le hν hε hs hc ht decay p q (fun _ => some l)
  unfold offCol
  cases h : τ i with
  | none =>
    simp only [zero_dotProduct,abs_zero]
    exact mul_nonneg (EulerSum.mixed_cost_pos hc).le (mark_decay_pos ht).le
  | some j' => simpa [offCol] using hm j' i

theorem slab_padj_bessel (p : Bool) (τ : I → Option I) (hτ : OptInj τ) {t : ℝ} (ht : 0 ≤ t) (v : J → ℝ) :
    ∑ i,(v ⬝ᵥ mflow (energyDriftMatrix U)ᵀ t (offCol U p τ i))^2 ≤ physRowConst ν*(v ⬝ᵥ v) := by
  simp_rw [← mflow_dual]
  exact (offCol_bessel hν hε hs p τ hτ _).trans (mul_le_mul_of_nonneg_left
    (mflow_contract _ _ (slab_drift_dissipative hν hε hs) slab_gamma_nonneg ht v) (physRowConst_nonneg ν))

theorem slab_padj_length (p : Bool) (τ : I → Option I) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    mflow (energyDriftMatrix U)ᵀ t (offCol U p τ i) ⬝ᵥ mflow (energyDriftMatrix U)ᵀ t (offCol U p τ i) ≤
      physRowConst ν :=
  (mflow_contract _ _ (transpose_dissipative _ _ (slab_drift_dissipative hν hε hs)) slab_gamma_nonneg ht _).trans
    (offCol_length hν hε hs p τ i)

/-- **le:gr-V for `𝖡_{L,S}`** on the slab. -/
theorem slab_LS_norm {j : ℕ} (L : Finset (Fin j)) (S : Finset (Fin j × Fin j)) (hS : S ⊆ pairs j)
    (hSL : ∀ p ∈ S,p.1 ∈ L ∧ p.2 ∈ L) (hεN : 6*(ε/ν^4)*S.card ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • bOpLS aP L S A ε)‖ ≤ Real.sqrt (2*Real.exp (grRate ν ε S.card*t)) := by
  refine opNorm_of_sq _ (by positivity) fun K => ?_
  have ea : (fun i => energyPositionRow U⁻¹ i)=fun i c => ν⁻¹*slabReading hν zero_le_one hε hs i c := by
    funext i c; simp only [slabReading,← mul_assoc,inv_mul_cancel₀ hν.ne',one_mul]
  have es : ν⁻¹^4*ε=ε/ν^4 := by rw [inv_pow,inv_mul_eq_div]
  rw [ea,Tensor.bOpLS_scale,es]
  refine Tensor.gr_V_LS _ _ hS hSL (Sum.inl (0,(0,0)))
    (slabReading_bessel hν zero_le_one hε hs) (Sum.elim (fun _ : I => (0:ℝ)) friction) (fun c => ?_)
    (driftT_symm_part hν zero_le_one hε hs) (Real.sqrt_nonneg _) (slab_leg_bound hν hε hs)
    (by positivity) hεN K ht
  cases c
  · exact le_rfl
  · exact slabFriction_nonneg _

/-- **le:gr-read (iii) for the adjoint propagation on the slab**: for `V(t)=e^{t𝖡_{L,S}}`
and a three-leg reading `D_J` with `J⊂L`,
`∫_0^h‖D_JV(t)^*g‖²dt≤2K_v²·(i)‖g‖²+2h(K_b‖g‖·13K_r)²`. -/
theorem slab_gr_read_three_adj {j : ℕ} (L : Finset (Fin j)) (S : Finset (Fin j × Fin j)) (hS : S ⊆ pairs j)
    (hSL : ∀ p ∈ S,p.1 ∈ L ∧ p.2 ∈ L) (sl : Fin 3 → Fin j) (hsl : Injective sl) (hsL : slotSet sl ⊆ L)
    (d : J) {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*S.card ≤ 1) (g : Ten J j) :
    ∫ t in (0)..h,‖readL sl hsl (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • tOpLS aP L S A ε) g)‖^2 ≤
      2*(restK ν ε (offS S sl).card h^2*
          (2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*‖g‖^2))+
        2*h*(restK ν ε S.card h*‖g‖*
          (13*(restK ν ε (offS S sl).card h*(|ε*3| *(S \ offS S sl).card*(2*pairQ ν C)))))^2 := by
  set cols : Fin 3 → I → J → ℝ := fun k i => offCol U (p k) (τ k) i
  set R := readL sl hsl cols
  set B := tOpLS aP L S A ε
  set B0 := tRef aP L S A ε sl
  set Kv := restK ν ε (offS S sl).card h
  set Kb := restK ν ε S.card h
  set Kr := Kv*(|ε*3| *(S \ offS S sl).card*(2*pairQ ν C))
  have hP := physRowConst_nonneg ν
  have hQ : 0 ≤ pairQ ν C := mul_nonneg (EulerSum.mixed_cost_pos hc).le (Real.sqrt_nonneg _)
  have hKv : 0 ≤ Kv := Real.sqrt_nonneg _
  have hKr : 0 ≤ Kr :=
    mul_nonneg hKv (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have hoS : offS S sl ⊆ pairs j := (offS_sub S sl).trans hS
  have hoL : ∀ p ∈ offS S sl,p.1 ∈ L \ slotSet sl ∧ p.2 ∈ L \ slotSet sl := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ⟨mem_sdiff.mpr ⟨(hSL p h1).1,h2.1⟩,mem_sdiff.mpr ⟨(hSL p h1).2,h2.2⟩⟩
  have hεR : 6*(ε/ν^4)*(offS S sl).card ≤ 1 := by
    refine le_trans ?_ hεN
    have : ((offS S sl).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (offS_sub S sl)
    have : 0 ≤ ε/ν^4 := by positivity
    nlinarith
  have hrest : ∀ s ∈ Set.Icc 0 h,‖NormedSpace.exp (s • tRest aP L S A ε sl)‖ ≤ Kv := by
    intro s hsI
    rw [tRest,norm_exp_tOpLS _ _ _ _ hoS]
    exact (slab_LS_norm hν hε hs _ _ hoS hoL hεR hsI.1).trans (sqrt_rate_mono _ hsI.2)
  set ρ : ℝ → ℝ := fun s => Kr*(1+|s|)^(-((14:ℝ)/13))
  have hρc : Continuous ρ := continuous_const.mul
    ((continuous_const.add continuous_abs).rpow_const fun x => Or.inl (by simp only [Pi.add_apply]; positivity))
  have hρ0 : ∀ s ∈ Set.Icc 0 h,0 ≤ ρ s := fun s _ => mul_nonneg hKr (Real.rpow_nonneg (by positivity) _)
  have hρ : ∀ s ∈ Set.Icc 0 h,‖R.comp (NormedSpace.exp (s • B0) * (B-B0))‖ ≤ ρ s := by
    intro s hsI
    refine R.comp _ |>.opNorm_le_bound (hρ0 s hsI) fun K => ?_
    change ‖R (NormedSpace.exp (s • B0) ((B-B0) K))‖ ≤ _
    have dec : ∀ u ∈ Set.Icc (0:ℝ) s,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
      fun u hu => decay u ⟨hu.1,hu.2.trans hsI.2⟩
    have hD := read_diff_adj aP L S A ε sl hsl hsL hS d cols s (κ:=EulerSum.mixedCost44 ν C*markDecay s)
      (β:=physRowConst ν) (Lc:=physRowConst ν) (βe:=physRowConst ν) (La:=physRowConst ν)
      (fun k i l => ?_) (fun k i l => ?_) (fun k v => ?_) (one_le_physRowConst ν) (fun k i => ?_) hP
      (fun v => ?_) (fun v => ?_) hP hP (fun i => ?_) K
    rotate_left
    · rw [flowMat_transpose_mulVec]; beta_reduce; rw [← position_site_row]
      exact slab_entry_adj hν hε hs hc hsI.1 dec _ _ _ l i
    · rw [flowMat_transpose_mulVec,drift_pos_row,neg_dotProduct,abs_neg]
      exact slab_entry_adj hν hε hs hc hsI.1 dec _ _ _ l i
    · simp_rw [flowMat_transpose_mulVec]; exact slab_padj_bessel hν hε hs _ _ (hτ k) hsI.1 v
    · rw [flowMat_transpose_mulVec]; exact slab_padj_length hν hε hs _ _ hsI.1 i
    · simp_rw [← position_site_row]; exact site_row_bessel hν hε hs false v
    · simp_rw [drift_pos_row,dotProduct_neg,neg_sq]; exact site_row_bessel hν hε hs true v
    · beta_reduce; rw [← position_site_row]; exact site_row_length hν hε hs false i
    refine hD.trans ?_
    have hm : 0 ≤ EulerSum.mixedCost44 ν C*markDecay s :=
      mul_nonneg (EulerSum.mixed_cost_pos hc).le (mark_decay_pos hsI.1).le
    have esq : Real.sqrt (physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay s)^2*
        (physRowConst ν*physRowConst ν^2)*(physRowConst ν*physRowConst ν))=
        EulerSum.mixedCost44 ν C*markDecay s*Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*
          (physRowConst ν*physRowConst ν)) := by
      rw [show physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay s)^2*(physRowConst ν*physRowConst ν^2)*
          (physRowConst ν*physRowConst ν)=(EulerSum.mixedCost44 ν C*markDecay s)^2*
            (physRowConst ν*(physRowConst ν*physRowConst ν^2)*(physRowConst ν*physRowConst ν)) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm]
    rw [esq]
    have hmd : markDecay s=(1+|s|)^(-((14:ℝ)/13)) := by rw [markDecay,abs_of_nonneg hsI.1]
    calc ‖NormedSpace.exp (s • tRest aP L S A ε sl)‖*(|ε*3| *(S \ offS S sl).card*
          (2*(EulerSum.mixedCost44 ν C*markDecay s*Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*
            (physRowConst ν*physRowConst ν)))))*‖K‖
        ≤ Kv*(|ε*3| *(S \ offS S sl).card*
          (2*(EulerSum.mixedCost44 ν C*markDecay s*Real.sqrt (physRowConst ν*(physRowConst ν*physRowConst ν^2)*
            (physRowConst ν*physRowConst ν)))))*‖K‖ := by gcongr; exact hrest s hsI
      _ = ρ s*‖K‖ := by simp only [ρ,Kr,pairQ,← hmd]; ring
  have hK : ∀ s ∈ Set.Icc 0 h,‖NormedSpace.exp (s • B)‖ ≤ Kb := fun s hsI => by
    rw [norm_exp_tOpLS _ _ _ _ hS]
    exact (slab_LS_norm hν hε hs L S hS hSL hεN hsI.1).trans (sqrt_rate_mono _ hsI.2)
  have D := duhamel_read_sq B B0 R hh ρ hρc hρ0 hρ hK g
  refine D.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ two_pos.le) ?_)
  · have pt : ∀ t ∈ Set.Icc 0 h,‖R (NormedSpace.exp (t • B0) g)‖^2 ≤ Kv^2*∑ q,read3 sl hsl cols
        (u3 sl (flowMat (A).transpose t) g) q^2 := by
      intro t ht
      rw [norm_readL_sq]
      refine (read3_tRef aP L S A ε sl hsl hsL d cols t g).trans (mul_le_mul_of_nonneg_right ?_
        (sum_nonneg fun _ _ => sq_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) (hrest t ht) 2
    have c1 : Continuous fun t : ℝ => ‖R (NormedSpace.exp (t • B0) g)‖^2 :=
      (R.continuous.comp ((ContinuousLinearMap.apply ℝ _ g).continuous.comp (exp_cont B0))).norm.pow 2
    have e2 : ∀ t : ℝ,∑ q,read3 sl hsl cols (u3 sl (flowMat (A).transpose t) g) q^2=
        ‖R (NormedSpace.exp (t • legOp (A).transpose (sl 0)) (NormedSpace.exp (t • legOp (A).transpose (sl 1))
          (NormedSpace.exp (t • legOp (A).transpose (sl 2)) g)))‖^2 := by
      intro t; rw [exp_legOp,exp_legOp,exp_legOp,norm_readL_sq]; rfl
    have c2 : Continuous fun t : ℝ => ∑ q,read3 sl hsl cols (u3 sl (flowMat (A).transpose t) g) q^2 := by
      simp_rw [e2]
      exact (R.continuous.comp ((exp_cont _).clm_apply ((exp_cont _).clm_apply
        ((exp_cont _).clm_apply continuous_const)))).norm.pow 2
    have e3 : ∀ t : ℝ,∑ q,read3 sl hsl cols (u3 sl (flowMat (A).transpose t) g) q^2=
        ∑ q,read3 sl hsl cols (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 0)
          (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 1) (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 2) g))) q^2 := by
      intro t; rw [flowMat_transpose]; rfl
    calc ∫ t in (0)..h,‖R (NormedSpace.exp (t • B0) g)‖^2
        ≤ ∫ t in (0)..h,Kv^2*∑ q,read3 sl hsl cols (u3 sl (flowMat (A).transpose t) g) q^2 :=
          intervalIntegral.integral_mono_on hh (c1.intervalIntegrable _ _)
            ((continuous_const.mul c2).intervalIntegrable _ _) pt
      _ = Kv^2*∫ t in (0)..h,∑ q,read3 sl hsl cols (u3 sl (flowMat (A).transpose t) g) q^2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simp_rw [e3]
          exact slab_gr_read_ten_adj hν hε hs sl hsl hc hh decay p τ hτ g
  · have hI : ∫ s in (0)..h,ρ s ≤ 13*Kr := by
      simp only [ρ]
      rw [intervalIntegral.integral_const_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (markDecay_integral_le hh) hKr
    have hI0 : 0 ≤ ∫ s in (0)..h,ρ s := intervalIntegral.integral_nonneg hh fun s hsI => hρ0 s hsI
    have hKb : 0 ≤ Kb*‖g‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hKb hI0)
      (mul_le_mul_of_nonneg_left hI hKb) 2) (by positivity)

end

end SlabHeat3D
