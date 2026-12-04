import SlabHeat3D.HartreeUniformBoundary
import SlabHeat3D.SingleLegFrame
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ}
local notation "I" => Site n M

def cutoffProfile (R : ℕ) (v : Field n M) (c : ℝ) (i : I) := if endDepth i.1≤R then v i else c

theorem cutoff_profile_nonneg {v : Field n M} {c : ℝ} (hv : ∀ i,0≤v i) (hc : 0≤c) (R : ℕ) (i : I) :
    0≤cutoffProfile R v c i := by unfold cutoffProfile; split <;> first | exact hv i | exact hc

theorem cutoff_mass_gap {α ε D c : ℝ} (ha : 0≤α) (hD : 0≤D) {v : Field n M}
    (h : ∀ i,|3*ε*(v i-c)|≤D*endWeight α i) (R : ℕ) (i : I) :
    |3*ε*(v i-cutoffProfile R v c i)|≤D*Real.exp (-α*(R:ℝ)) := by
  unfold cutoffProfile; split
  · simp; positivity
  · rename_i hi; apply (h i).trans; apply mul_le_mul_of_nonneg_left _ hD
    apply Real.exp_le_exp.mpr
    have d : (R:ℝ)≤endDepth i.1 := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hi))
    exact mul_le_mul_of_nonpos_left d (neg_nonpos.mpr ha)

variable [NeZero M]

theorem open_hartree_difference_action (ν g ε : ℝ) (v w q : Field n M) (i : I) :
    ((hartreeMatrix ν g ε v-hartreeMatrix ν g ε w) *ᵥ q) i=3*ε*(v i-w i)*q i := by
  simp only [hartreeMatrix,add_sub_add_right_eq_sub,sub_mulVec,Pi.sub_apply,mulVec_diagonal]; ring

theorem hartree_stiffness_difference_length {ν g ε D : ℝ} {v w : Field n M} (hD : 0≤D)
    (h : ∀ i,|3*ε*(v i-w i)|≤D) (q : Field n M) :
    legLength ((hartreeMatrix ν g ε v-hartreeMatrix ν g ε w) *ᵥ q)≤D*legLength q := by
  apply leg_length_bound hD
  unfold legMass; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
  rw [open_hartree_difference_action,mul_pow]
  exact mul_le_mul_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

theorem open_hartree_inverse_length {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) (q : Field n M) :
    legLength ((hartreeMatrix ν g ε v)⁻¹ *ᵥ q)≤(1/ν^2)*legLength q := by
  let K := hartreeMatrix ν g ε v
  let x := K⁻¹ *ᵥ q
  have ex : K *ᵥ x=q := by dsimp only [x]; rw [mulVec_mulVec,mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp (physical_hartree_posDef hν hg hε hv).isUnit),one_mulVec]
  have h := physical_hartree_coercive (ν:=ν) hg hε hv x
  change ν^2*legMass x≤x ⬝ᵥ (K *ᵥ x) at h
  rw [ex,←leg_length_sq] at h
  have b := h.trans ((le_abs_self _).trans (abs_leg_dot_le x q))
  change legLength x≤_
  by_cases z : legLength x=0
  · rw [z]; apply mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · have p : 0<legLength x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm z)
    have a : ν^2*legLength x≤legLength q := le_of_mul_le_mul_left (a:=legLength x) (by linarith only [b,show legLength x*(ν^2*legLength x)=ν^2*legLength x^2 by ring]) p
    calc _ ≤ legLength q/ν^2 := (le_div_iff₀ (sq_pos_of_pos hν)).mpr (by linarith only [a,mul_comm (legLength x) (ν^2)])
         _ = _ := by ring

theorem hartree_inverse_difference_length {ν g ε D : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v w : Field n M} (hv : ∀ i,0≤v i) (hw : ∀ i,0≤w i) (hD : 0≤D)
    (h : ∀ i,|3*ε*(v i-w i)|≤D) (q : Field n M) :
    legLength (((hartreeMatrix ν g ε v)⁻¹-(hartreeMatrix ν g ε w)⁻¹) *ᵥ q)≤(D/ν^4)*legLength q := by
  let K := hartreeMatrix ν g ε v
  let L := hartreeMatrix ν g ε w
  have k := K.isUnit_iff_isUnit_det.mp (physical_hartree_posDef hν hg hε hv).isUnit
  have l := L.isUnit_iff_isUnit_det.mp (physical_hartree_posDef hν hg hε hw).isUnit
  have eq : K⁻¹-L⁻¹=K⁻¹*(L-K)*L⁻¹ := by rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,mul_nonsing_inv L l,Matrix.mul_one,nonsing_inv_mul K k,Matrix.one_mul]
  change legLength ((K⁻¹-L⁻¹) *ᵥ q)≤_
  rw [eq,←mulVec_mulVec,←mulVec_mulVec]
  have hh (i : I) : |3*ε*(w i-v i)|≤D := by rw [abs_mul,abs_sub_comm,←abs_mul]; exact h i
  apply (open_hartree_inverse_length hν hg hε hv _).trans
  apply (mul_le_mul_of_nonneg_left ((hartree_stiffness_difference_length hD hh _).trans
    (mul_le_mul_of_nonneg_left (open_hartree_inverse_length hν hg hε hw _) hD)) (by positivity)).trans_eq
  ring

/-- Initial qq covariance after cutting only the small interior mass correction. -/
theorem physical_cutoff_initial_covariance {ν g e : ℝ} (hν : 0<ν) (hg : 0≤g) (hs : 3*e<ν^4) :
    ∃ α : ℝ,0<α ∧ ∃ C : ℝ,0≤C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (he : ε≤e)
      (R : ℕ) (q : Field n M),
      let small : 3*ε<ν^4 := lt_of_le_of_lt (by linarith) hs
      let v := hartreeProfile n M hν hg hε small
      let c := periodicHartreeValue hν hg hε n M small
      legLength (((hartreeMatrix ν g ε v)⁻¹-(hartreeMatrix ν g ε (cutoffProfile R v c))⁻¹) *ᵥ q)≤
        (C*ε*Real.exp (-α*(R:ℝ))/ν^4)*legLength q := by
  obtain ⟨α,ha,C,hC,b⟩ := physical_hartree_boundary_layer hν hg hs
  refine ⟨α,ha,C,hC,?_⟩; intro n M inst ε hε he R q small v c
  have hv (i : Site n M) : 0≤v i := ((physical_hartree_self_consistent hν hg hε small).1 i).1.le
  have hc : 0≤c := (physical_periodic_hartree_value hν hg hε n M small).1.le
  exact hartree_inverse_difference_length hν hg hε hv (cutoff_profile_nonneg hv hc R)
    (mul_nonneg (mul_nonneg hC hε) (Real.exp_pos _).le)
    (cutoff_mass_gap ha.le (mul_nonneg hC hε) (b n M ε hε he) R) q

end
end SlabHeat3D
