import SlabHeat3D.M4ReadOne
import SlabHeat3D.M4GrVSlab
import SlabHeat3D.MixedLagBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# M4: le:gr-read (i) on the slab

growing.tex, Lemma le:gr-read (i), for the slab drift `C` (`ν` arbitrary,
`g=1`): three slots read by position or momentum columns at sites
`τ_k(i)` (offsets, zero outside the slab: `offCol`), each `τ_k` injective where
defined. "By Lemma le:decay and Corollary co:mixed, every entry of `U(t)` or
`U(t)^*` between two physical columns is at most `Cϱ(t)`, and the matrices are
uniformly bounded." The maximal entry is `mixed_forward_bound` (position and
momentum, the momentum-momentum entry by the second-order backward difference),
the square sums come from the Bessel bound of the physical rows
(`physical_position_analysis`) and the contraction of `e^{tC}`.

Paper note (recorded in MINIMAL_PROOF_SET): co:mixed covers rows `a_i` against
all columns; the momentum-momentum entries `-H''` used for momentum slots are
bounded by the second-order difference quotient of le:three-src
(`(1+u)^{-175/162}≤(1+u)^{-14/13}`), not by co:mixed. Constants only.
-/

namespace SlabHeat3D
open Matrix MeasureTheory intervalIntegral FiniteMin
open scoped BigOperators

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- A reading column at the site `τ(i)`, zero when `τ(i)` is outside the slab. -/
def offCol (B : Matrix I I ℝ) (p : Bool) (τ : I → Option I) (i : I) : J → ℝ :=
  match τ i with
  | some j => siteReadingRow B⁻¹ p j
  | none => 0

/-- Injective where defined. -/
def OptInj (τ : I → Option I) : Prop := ∀ i i' j,τ i=some j → τ i'=some j → i=i'

theorem offCol_sum_le (B : Matrix I I ℝ) (p : Bool) (τ : I → Option I) (hτ : OptInj τ)
    (v : J → ℝ) : ∑ i,(v ⬝ᵥ offCol B p τ i)^2 ≤ ∑ j,(v ⬝ᵥ siteReadingRow B⁻¹ p j)^2 := by
  classical
  set w : I → ℝ := fun j => (v ⬝ᵥ siteReadingRow B⁻¹ p j)^2
  have hw : ∀ j,0 ≤ w j := fun j => sq_nonneg _
  -- split `I` by whether `τ i` is defined
  have e : ∀ i,(v ⬝ᵥ offCol B p τ i)^2=match τ i with | some j => w j | none => 0 := by
    intro i; unfold offCol; cases τ i <;> simp [w]
  simp_rw [e]
  let S := Finset.univ.filter fun i => (τ i).isSome
  have hS : ∑ i,(match τ i with | some j => w j | none => 0)=
      ∑ i ∈ S,(match τ i with | some j => w j | none => 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Option.not_isSome_iff_eq_none] at hi
    rw [hi]
  rw [hS]
  let f : I → I := fun i => (τ i).getD i
  have hf : ∀ i ∈ S,(match τ i with | some j => w j | none => 0)=w (f i) := by
    intro i hi
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Option.isSome_iff_exists] at hi
    obtain ⟨j,hj⟩ := hi
    simp [f,hj]
  rw [Finset.sum_congr rfl hf]
  have hinj : Set.InjOn f S := by
    intro i hi i' hi' hii
    simp only [S,Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_setOf_eq,Option.isSome_iff_exists] at hi hi'
    obtain ⟨j,hj⟩ := hi; obtain ⟨j',hj'⟩ := hi'
    simp only [f,hj,hj',Option.getD_some] at hii
    subst hii
    exact hτ i i' j hj hj'
  rw [← Finset.sum_image (g:=f) (fun i hi i' hi' h => hinj hi hi' h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw j

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- The Bessel constant and the length bound of the physical rows. -/
def physRowConst (ν : ℝ) : ℝ := max 1 (1/ν^2)

theorem physRowConst_nonneg (ν : ℝ) : 0 ≤ physRowConst ν := le_trans zero_le_one (le_max_left _ _)

theorem dot_self_eq_legMass (v : J → ℝ) : v ⬝ᵥ v=legMass v := by
  simp [dotProduct,legMass,sq]

theorem site_row_bessel (p : Bool) (v : J → ℝ) :
    ∑ j,(v ⬝ᵥ siteReadingRow U⁻¹ p j)^2 ≤ physRowConst ν*(v ⬝ᵥ v) := by
  rw [dot_self_eq_legMass]
  cases p with
  | false =>
    have h := physical_position_analysis hν zero_le_one hε hs v
    simp only [legMass] at h
    simp_rw [position_site_row,dotProduct_comm v]
    refine h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (leg_mass_nonneg v))
  | true =>
    have e : ∀ j : I,v ⬝ᵥ siteReadingRow U⁻¹ true j=v (.inr j) := by
      intro j
      simp [siteReadingRow,dotProduct,chartEntry,Fintype.sum_sum_type]
    simp_rw [e]
    calc ∑ j : I,v (.inr j)^2 ≤ legMass v := by
          simp only [legMass,Fintype.sum_sum_type]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ physRowConst ν*legMass v := le_mul_of_one_le_left (leg_mass_nonneg v) (le_max_left _ _)

theorem site_row_length (p : Bool) (j : I) :
    siteReadingRow U⁻¹ p j ⬝ᵥ siteReadingRow U⁻¹ p j ≤ physRowConst ν := by
  rw [dot_self_eq_legMass]
  cases p with
  | false =>
    rw [position_site_row]
    exact (physical_position_length hν zero_le_one hε hs j).trans (le_max_right _ _)
  | true =>
    have : legMass (siteReadingRow U⁻¹ true j)=1 := by
      simp [legMass,siteReadingRow,chartEntry,Fintype.sum_sum_type]
    rw [this]; exact le_max_left _ _

theorem offCol_bessel (p : Bool) (τ : I → Option I) (hτ : OptInj τ) (v : J → ℝ) :
    ∑ i,(v ⬝ᵥ offCol U p τ i)^2 ≤ physRowConst ν*(v ⬝ᵥ v) :=
  (offCol_sum_le _ p τ hτ v).trans (site_row_bessel hν hε hs p v)

theorem offCol_length (p : Bool) (τ : I → Option I) (i : I) :
    offCol U p τ i ⬝ᵥ offCol U p τ i ≤ physRowConst ν := by
  unfold offCol
  cases τ i with
  | none => simpa using physRowConst_nonneg ν
  | some j => exact site_row_length hν hε hs p j

/-- The slab drift is dissipative: `C+Cᵀ=-2diag(0,friction)`. -/
theorem slab_drift_dissipative :
    energyDriftMatrix U+(energyDriftMatrix U)ᵀ=
      -2 • diagonal (Sum.elim (fun _ : I => (0:ℝ)) friction) := by
  have h := driftT_symm_part (n:=n) (M:=M) hν zero_le_one hε hs
  rw [transpose_transpose,add_comm] at h
  rw [h]; ext a b; simp

theorem slab_gamma_nonneg : ∀ x : J,0 ≤ Sum.elim (fun _ : I => (0:ℝ)) friction x := by
  intro x; cases x
  · exact le_rfl
  · exact slabFriction_nonneg _

/-- The maximal entry: a stationary entry between two physical columns. -/
theorem offCol_stat_le {C N : ℝ} (hc : 0<C)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Bool) (τ : I → Option I) {u t : ℝ} (hu : u ∈ Set.Icc 0 N) (ht : t ∈ Set.Icc 0 N) (i i' : I) :
    |stat (energyDriftMatrix U) (offCol U p τ i) (offCol U p τ i') u t| ≤
      EulerSum.mixedCost44 ν C*markDecay |u-t| := by
  have hK : 0 ≤ EulerSum.mixedCost44 ν C*markDecay |u-t| :=
    mul_nonneg (EulerSum.mixed_cost_pos hc).le (mark_decay_pos (abs_nonneg _)).le
  -- an entry between two site rows at lag `r`
  have key : ∀ r,0 ≤ r → r ≤ N → ∀ j j' : I,
      |mflow (energyDriftMatrix U) r (siteReadingRow U⁻¹ p j) ⬝ᵥ siteReadingRow U⁻¹ p j'| ≤
        EulerSum.mixedCost44 ν C*markDecay r := by
    intro r hr hrN j j'
    have e : mflow (energyDriftMatrix U) r (siteReadingRow U⁻¹ p j) ⬝ᵥ siteReadingRow U⁻¹ p j'=
        EulerSum.forward44 U r p p j j' := by
      rw [dotProduct_comm]
      change siteReadingRow U⁻¹ p j' ⬝ᵥ oneStateFlow U r (siteReadingRow U⁻¹ p j)=_
      rw [← coefficient_state_flow_duality,dotProduct_comm]; rfl
    rw [e]
    exact EulerSum.mixed_forward_bound hν hε hs hc hr
      (fun v hv => decay v ⟨hv.1,hv.2.trans hrN⟩) p p j j'
  unfold stat
  by_cases h : t ≤ u
  · rw [if_pos h,abs_of_nonneg (sub_nonneg.2 h)]
    unfold offCol
    cases τ i with
    | none => simpa using hK.trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 h)])
    | some j =>
      cases τ i' with
      | none => simpa using hK.trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 h)])
      | some j' => exact key _ (sub_nonneg.2 h) (by linarith [hu.2,ht.1]) j j'
  · have h' : u ≤ t := le_of_not_ge h
    rw [if_neg h,abs_sub_comm,abs_of_nonneg (sub_nonneg.2 h')]
    unfold offCol
    cases τ i' with
    | none => simpa using hK.trans_eq (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 h')])
    | some j' =>
      cases τ i with
      | none => simpa using hK.trans_eq (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 h')])
      | some j => exact key _ (sub_nonneg.2 h') (by linarith [ht.2,hu.1]) j' j

theorem markDecay_integral_le {N : ℝ} (hN : 0 ≤ N) :
    ∫ t in (0)..N,(1+|t|)^(-((14:ℝ)/13)) ≤ 13 := by
  rw [intervalIntegral.integral_congr (g:=fun t => (1+t)^(-((14:ℝ)/13))) fun t ht => by
    rw [Set.uIcc_of_le hN] at ht; simp only [abs_of_nonneg ht.1]]
  rw [intervalIntegral.integral_comp_add_left (fun x => x^(-((14:ℝ)/13))) 1,
    integral_rpow (Or.inr ⟨by norm_num,by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have h1 : (0:ℝ) ≤ (1+N)^(-((14:ℝ)/13)+1) := Real.rpow_nonneg (by linarith) _
  norm_num at h1 ⊢
  linarith

/-- **le:gr-read (i) on the slab.** -/
theorem slab_gr_read_one {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (f : (Fin 3 → J) → ℝ) :
    ∫ t in (0)..N,∑ i,(∑ x,(∏ k,oneStateFlow U t (offCol U (p k) (τ k) i) (x k))*f x)^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*∑ x,f x^2 := by
  set K := EulerSum.mixedCost44 ν C
  have hK : 0 ≤ K := (EulerSum.mixed_cost_pos hc).le
  set ρ : ℝ → ℝ := fun r => K*(1+|r|)^(-((14:ℝ)/13))
  have hρc : Continuous ρ := continuous_const.mul
    ((continuous_const.add continuous_abs).rpow_const fun r => Or.inl (by have := abs_nonneg r; linarith : (0:ℝ) < 1+|r|).ne')
  have hρ0 : ∀ r,0 ≤ ρ r := fun r => mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have hR : ∫ t in (0)..N,ρ t ≤ 13*K := by
    rw [intervalIntegral.integral_const_mul]
    nlinarith [markDecay_integral_le hN]
  have hρ : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i i',
      |stat (energyDriftMatrix U) (offCol U (p 0) (τ 0) i) (offCol U (p 0) (τ 0) i') u t| ≤ ρ |u-t| := by
    intro u hu t ht i i'
    refine (offCol_stat_le hν hε hs hc decay (p 0) (τ 0) hu ht i i').trans_eq ?_
    simp only [ρ,K,markDecay,abs_abs]
  have hsq : ∀ k : Fin 3,k ≠ 0 → ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,
      (∀ i,∑ i',stat (energyDriftMatrix U) (offCol U (p k) (τ k) i) (offCol U (p k) (τ k) i') u t^2 ≤
        physRowConst ν*physRowConst ν) ∧
      ∀ i',∑ i,stat (energyDriftMatrix U) (offCol U (p k) (τ k) i) (offCol U (p k) (τ k) i') u t^2 ≤
        physRowConst ν*physRowConst ν := fun k _ u _ t _ =>
    stat_sq_bessel _ _ (slab_drift_dissipative hν hε hs) slab_gamma_nonneg _ (physRowConst_nonneg ν)
      (offCol_bessel hν hε hs (p k) (τ k) (hτ k)) (offCol_length hν hε hs (p k) (τ k)) u t
  exact gr_read_one _ _ (slab_drift_dissipative hν hε hs) slab_gamma_nonneg hN
    (fun k i => offCol U (p k) (τ k) i) f hρc hρ0 hR
    (mul_nonneg (physRowConst_nonneg ν) (physRowConst_nonneg ν)) hρ hsq

/-- **le:gr-read (i) on the slab, adjoint propagation** ("the adjoint follows
by reversing the momenta"): the same bound for `U(t)^*=e^{tC}`, whose readings
propagate the columns by `e^{tCᵀ}`. -/
theorem slab_gr_read_one_adj {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (f : (Fin 3 → J) → ℝ) :
    ∫ t in (0)..N,∑ i,(∑ x,(∏ k,mflow (energyDriftMatrix U)ᵀ t (offCol U (p k) (τ k) i) (x k))*f x)^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*∑ x,f x^2 := by
  set K := EulerSum.mixedCost44 ν C
  have hK : 0 ≤ K := (EulerSum.mixed_cost_pos hc).le
  set ρ : ℝ → ℝ := fun r => K*(1+|r|)^(-((14:ℝ)/13))
  have hρc : Continuous ρ := continuous_const.mul
    ((continuous_const.add continuous_abs).rpow_const fun r => Or.inl (by have := abs_nonneg r; linarith : (0:ℝ) < 1+|r|).ne')
  have hρ0 : ∀ r,0 ≤ ρ r := fun r => mul_nonneg hK (Real.rpow_nonneg (by positivity) _)
  have hR : ∫ t in (0)..N,ρ t ≤ 13*K := by
    rw [intervalIntegral.integral_const_mul]
    nlinarith [markDecay_integral_le hN]
  have hAT := transpose_dissipative _ _ (slab_drift_dissipative (n:=n) (M:=M) hν hε hs)
  have hρ : ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,∀ i i',
      |stat (energyDriftMatrix U)ᵀ (offCol U (p 0) (τ 0) i) (offCol U (p 0) (τ 0) i') u t| ≤ ρ |u-t| := by
    intro u hu t ht i i'
    rw [stat_transpose]
    refine (offCol_stat_le hν hε hs hc decay (p 0) (τ 0) hu ht i' i).trans_eq ?_
    simp only [ρ,K,markDecay,abs_abs]
  have hsq : ∀ k : Fin 3,k ≠ 0 → ∀ u ∈ Set.Icc 0 N,∀ t ∈ Set.Icc 0 N,
      (∀ i,∑ i',stat (energyDriftMatrix U)ᵀ (offCol U (p k) (τ k) i) (offCol U (p k) (τ k) i') u t^2 ≤
        physRowConst ν*physRowConst ν) ∧
      ∀ i',∑ i,stat (energyDriftMatrix U)ᵀ (offCol U (p k) (τ k) i) (offCol U (p k) (τ k) i') u t^2 ≤
        physRowConst ν*physRowConst ν := fun k _ u _ t _ =>
    stat_sq_bessel _ _ hAT slab_gamma_nonneg _ (physRowConst_nonneg ν)
      (offCol_bessel hν hε hs (p k) (τ k) (hτ k)) (offCol_length hν hε hs (p k) (τ k)) u t
  exact gr_read_one _ _ hAT slab_gamma_nonneg hN
    (fun k i => offCol U (p k) (τ k) i) f hρc hρ0 hR
    (mul_nonneg (physRowConst_nonneg ν) (physRowConst_nonneg ν)) hρ hsq

end

end SlabHeat3D
