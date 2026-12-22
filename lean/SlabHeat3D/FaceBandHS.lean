import SlabHeat3D.FaceBandNull
import SlabHeat3D.FaceBandTwo

/-! # M3, Lemma le:fibre: Hilbert–Schmidt form of the band statement

A quadratic coefficient is a real matrix `Y` over phase coordinates; its
coefficient norm is the Hilbert–Schmidt norm. The one-leg actions are left
and right multiplication and `C₂Y=CᵀY+YC` is `twoLeg`. This file restates
`band_null` for two legs in that form.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

section general
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The Hilbert–Schmidt norm of a real matrix. -/
def hsN (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (∑ i,∑ j,A i j^2)

theorem hsN_eq (A : Matrix ι κ ℝ) : hsN A=‖WithLp.toLp 2 (fun q : ι × κ => A q.1 q.2)‖ := by
  rw [EuclideanSpace.norm_eq,hsN,Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs,sq_abs]

theorem hsN_nonneg (A : Matrix ι κ ℝ) : 0≤hsN A := Real.sqrt_nonneg _

theorem hsN_sq (A : Matrix ι κ ℝ) : hsN A^2=∑ i,∑ j,A i j^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem hsN_add (A B : Matrix ι κ ℝ) : hsN (A+B)≤hsN A+hsN B := by
  simp only [hsN_eq]; exact norm_add_le (WithLp.toLp 2 _) (WithLp.toLp 2 _)

theorem hsN_sub (A B : Matrix ι κ ℝ) : hsN (A-B)≤hsN A+hsN B := by
  simp only [hsN_eq]; exact norm_sub_le (WithLp.toLp 2 _) (WithLp.toLp 2 _)

theorem hsN_smul (c : ℝ) (A : Matrix ι κ ℝ) : hsN (c • A)=|c| * hsN A := by
  simp only [hsN_eq]
  exact (norm_smul c (WithLp.toLp 2 (fun q : ι × κ => A q.1 q.2)))

theorem hsN_neg (A : Matrix ι κ ℝ) : hsN (-A)=hsN A := by simp [hsN]

theorem hsN_zero : hsN (0 : Matrix ι κ ℝ)=0 := by simp [hsN]

theorem hsN_tr (A : Matrix ι κ ℝ) : hsN Aᵀ=hsN A := by
  unfold hsN; rw [sum_comm]; rfl

theorem hsN_mul_left [DecidableEq ι] (A : Matrix τ ι ℝ) (X : Matrix ι κ ℝ) :
    hsN (A*X)≤‖A‖*hsN X := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hsN_nonneg _))
  rw [mul_pow,hsN_sq,hsN_sq,sum_comm,sum_comm (f:=fun i j => X i j^2),mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [mul_apply] using array192 (A:=A) le_rfl (fun i => X i j)

theorem hsN_mul_right [DecidableEq κ] [DecidableEq τ] (X : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) :
    hsN (X*B)≤hsN X*‖B‖ := by
  rw [←hsN_tr,transpose_mul,mul_comm]
  refine (hsN_mul_left _ _).trans_eq ?_
  rw [transpose_norm192,hsN_tr]

theorem entry_le_norm [DecidableEq κ] (A : Matrix ι κ ℝ) (i : ι) (j : κ) : |A i j|≤‖A‖ := by
  have h := array192 (A:=A) le_rfl (Pi.single j 1)
  have e (i : ι) : ∑ k,A i k*(Pi.single j 1 : κ → ℝ) k=A i j := by
    simp [Pi.single_apply]
  have e' : ∑ k,(Pi.single j 1 : κ → ℝ) k^2=1 := by simp [Pi.single_apply]
  simp only [e,e',mul_one] at h
  have q := (single_le_sum (f:=fun i => A i j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  exact abs_le_of_sq_le_sq q (norm_nonneg _)

theorem hsN_had {c : ℝ} (hc : 0≤c) {S : Matrix ι κ ℝ} (h : ∀ i j,|S i j|≤c) (X : Matrix ι κ ℝ) :
    hsN (S ⊙ X)≤c*hsN X := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (hsN_nonneg _))
  rw [mul_pow,hsN_sq,hsN_sq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [hadamard_apply,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2

theorem hsN_had_norm [DecidableEq κ] (S X : Matrix ι κ ℝ) : hsN (S ⊙ X)≤‖S‖*hsN X :=
  hsN_had (norm_nonneg _) (entry_le_norm S) X

end general

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- A quadratic coefficient as a two-slot tensor. -/
def pairSlots (Y : Matrix J J ℝ) : ComplexSlots J 2 := fun v => (Y (v 0) (v 1):ℂ)

theorem pair_leg_zero (A Y : Matrix J J ℝ) : leg194 A 0 (pairSlots Y)=pairSlots (A*Y) := by
  funext v
  simp only [leg194,pairSlots,mul_apply,Function.update_self,Complex.ofReal_sum,Complex.ofReal_mul]
  rfl

theorem pair_leg_one (A Y : Matrix J J ℝ) : leg194 A 1 (pairSlots Y)=pairSlots (Y*Aᵀ) := by
  funext v
  simp only [leg194,pairSlots,mul_apply,Function.update_self,Complex.ofReal_sum,Complex.ofReal_mul,
    transpose_apply]
  exact sum_congr rfl fun x _ => mul_comm _ _

omit [NeZero M] in
theorem pair_slots_add (Y Z : Matrix J J ℝ) : pairSlots (Y+Z)=pairSlots Y+pairSlots Z := by
  funext v; simp [pairSlots]

theorem pair_harmonic (U : Matrix I I ℝ) (Y : Matrix J J ℝ) :
    harmonicAction U (pairSlots Y)=pairSlots (twoLeg U Y) := by
  have e (h : Fin 2) : driftLeg U h (pairSlots Y)=leg194 (energyDriftMatrix U)ᵀ h (pairSlots Y) := rfl
  funext v
  change (∑ h : Fin 2,driftLeg U h (pairSlots Y) v)=_
  rw [Fin.sum_univ_two,e,e,pair_leg_zero,pair_leg_one,transpose_transpose,twoLeg,pair_slots_add]
  rfl

theorem pair_length (Y : Matrix J J ℝ) : cLength (pairSlots Y)=hsN Y := by
  unfold cLength cMass hsN
  congr 1
  rw [←Equiv.sum_comp (finTwoArrowEquiv J).symm,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp [pairSlots]

/-- Volume rescaling: the normalized layer size becomes the HS norm. -/
theorem pair_layer (Y : Matrix J J ℝ) :
    layerSize ((Real.sqrt (slabVolume n M):ℂ) • pairSlots Y)=hsN Y := by
  have v : 0<Real.sqrt (slabVolume n M) := Real.sqrt_pos.2 slab_volume_pos
  rw [smul_layer_size,layerSize,pair_length,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v,
    mul_div_cancel₀ _ v.ne']

variable {ν b : ℝ}

/-- **Face bands of approximate null quadratics**, first claim of Lemma
le:fibre: `‖Y‖≤b`, `‖C₂Y‖≤τ`, `n≥n₀` make both legs of `Y` small in the
bands of width `d`. -/
theorem band_null_hs (p : 0<ν) (hb : 0<b) (d : ℕ) {δ : ℝ} (hd : 0<δ) :
    ∃ τ>0,∃ n₀ : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),n₀≤n → hsN Y≤b →
      hsN (twoLeg (hartreeEnergyRoot n M p zero_le_one a s) Y)≤τ →
        hsN (band204 d*Y)<δ ∧ hsN (Y*band204 d)<δ := by
  obtain ⟨τ,τ0,n₀,h⟩ := band_null (ν:=ν) p hb d hd
  refine ⟨τ,τ0,n₀,?_⟩
  intro n M _ ε a s Y hn hY hC
  have e (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (i : Fin 2) (c : ℂ) :
      leg194 A i (c • pairSlots Y)=c • leg194 A i (pairSlots Y) := by
    funext v; simp only [leg194,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hc : harmonicAction (hartreeEnergyRoot n M p zero_le_one a s)
      ((Real.sqrt (slabVolume n M):ℂ) • pairSlots Y)=
      (Real.sqrt (slabVolume n M):ℂ) • pairSlots (twoLeg (hartreeEnergyRoot n M p zero_le_one a s) Y) := by
    rw [←pair_harmonic]
    funext v
    simp only [harmonicAction,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [driftLeg,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have u (i : Fin 2) := h n M a s 1 i ((Real.sqrt (slabVolume n M):ℂ) • pairSlots Y) hn
    ((pair_layer Y).trans_le hY) (by rw [hc,pair_layer]; exact hC)
  have bt : (band204 d : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ=band204 d := by
    rw [band_matrix205]; exact diagonal_transpose _
  constructor
  · have := u 0; rwa [e,pair_leg_zero,pair_layer] at this
  · have := u 1; rwa [e,pair_leg_one,pair_layer,bt] at this

end
end SlabHeat3D.EulerSum
