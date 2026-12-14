import SlabHeat3D.TransverseModes

/-! # M3, Lemma st-symbol: the zeroth-order end potential `V^{(0)}`

Paper (Lemma st-symbol): "`V^{(0)}` is diagonal with entries
`3((K^{-1}_{slab})_{ii}^{site}-(K^{-1}_∞)_{00}^{site})`, the difference of
the harmonic single-site variances of the slab and of the infinite column
with the same transverse period. `V^{(0)}` is end-bounded, nonnegative,
and `V^{(0)}_{00} ≥ 3/121`." Proof: "`K^{-1}` satisfies the same
reflection formula. The normal kernel of the harmonic column inverse in
each mode is nonnegative …, and at the first layer the extra mirror image
at distance one contributes at least `1/a²`. Averaging over the modes
gives `V^{(0)}_{00} ≥ 3/121`."

Here `ν=g=1` as in `StableEstimate`, so the mode `k` has `a_k=3+τ_k ∈ [3,11]`.
The infinite column with transverse period `M` has, in mode `k`, the
normal kernel `G_{a_k}` (`colKernel`, solving the column equation
`colKernel_eq`), so its single-site variance is `M^{-2}Σ_kG_{a_k}(0)`.
-/

namespace SlabHeat3D
open Matrix Finset Real
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- `a_k=3+τ_k`. -/
def modeA (k : Face M) : ℝ := 3+transEig k

theorem modeA_range (k : Face M) : 3 ≤ modeA k ∧ modeA k ≤ 11 := by
  have := transEig_range k; unfold modeA; constructor <;> linarith

theorem modeMat_one (k : Face M) :
    modeMat n 1 1 k=modeA k • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+pathMatrix (n+1) := by
  simp only [modeMat,modeA,one_smul,one_pow,one_mul]; congr 2; ring

/-- In each mode the slab inverse is the reflected column kernel. -/
theorem modeMat_one_inv (k : Face M) :
    (modeMat n 1 1 k)⁻¹=reflMat (colKernel (modeA k)) (n+1) := by
  rw [modeMat_one]
  exact Matrix.inv_eq_right_inv (slab_inverse (by linarith [(modeA_range k).1]))

/-- The harmonic single-site variance of the slab at layer `l`. -/
def slabSiteVar (n M : ℕ) [NeZero M] (l : Fin (n+1)) : ℝ :=
  (hartreeMatrix 1 1 0 (0 : Field n M))⁻¹ (l,0) (l,0)

/-- The harmonic single-site variance of the infinite column. -/
def columnSiteVar (M : ℕ) [NeZero M] : ℝ := (1/(M:ℝ)^2)*∑ k : Face M,colKernel (modeA k) 0

/-- `V^{(0)}_{ll}`. -/
def endPotential0 (n M : ℕ) [NeZero M] (l : Fin (n+1)) : ℝ := 3*(slabSiteVar n M l-columnSiteVar M)

theorem slabSiteVar_modes (l : Fin (n+1)) :
    slabSiteVar n M l=(1/(M:ℝ)^2)*∑ k : Face M,reflMat (colKernel (modeA k)) (n+1) l l := by
  rw [slabSiteVar,harmonic_site_modes one_pos zero_le_one]
  simp_rw [modeMat_one_inv]

theorem endPotential0_modes (l : Fin (n+1)) :
    endPotential0 n M l=3*((1/(M:ℝ)^2)*∑ k : Face M,
      (reflMat (colKernel (modeA k)) (n+1) l l-colKernel (modeA k) 0)) := by
  rw [endPotential0,slabSiteVar_modes,columnSiteVar,sum_sub_distrib]; ring

/-- **`V^{(0)}` is nonnegative; more precisely it dominates the mode
average of the mirror image at distance `2l+1`.** -/
theorem endPotential0_lower (l : Fin (n+1)) :
    3*((1/(M:ℝ)^2)*∑ k : Face M,colKernel (modeA k) (2*(l:ℕ)+1)) ≤ endPotential0 n M l := by
  rw [endPotential0_modes]
  gcongr with k
  exact (slab_inverse_diag (by linarith [(modeA_range k).1]) l).1

theorem endPotential0_nonneg (l : Fin (n+1)) : 0 ≤ endPotential0 n M l := by
  refine le_trans ?_ (endPotential0_lower l)
  have := fun k : Face M => colKernel_nonneg (a:=modeA k) (by linarith [(modeA_range k).1]) (2*(l:ℕ)+1)
  have : 0 ≤ ∑ k : Face M,colKernel (modeA k) (2*(l:ℕ)+1) := sum_nonneg fun k _ => this k
  positivity

/-- **`V^{(0)}_{00} ≥ 3/121`.** -/
theorem endPotential0_first : 3/121 ≤ endPotential0 n M 0 := by
  refine le_trans ?_ (endPotential0_lower 0)
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,zero_add]
  have b (k : Face M) : 1/121 ≤ colKernel (modeA k) 1 := by
    have r := modeA_range k
    refine le_trans ?_ (slab_inverse_diag (N:=1) (by linarith) 0).2
    rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith
  have s := sum_le_sum (s:=univ) fun k (_ : k ∈ univ) => b k
  rw [sum_const,nsmul_eq_mul,card_univ] at s
  have c : (Fintype.card (Face M):ℝ)=(M:ℝ)^2 := by simp [ZMod.card]; ring
  rw [c] at s
  have M0 : (0:ℝ)<(M:ℝ)^2 := by have := NeZero.ne M; positivity
  have : 1/121 ≤ 1/(M:ℝ)^2*∑ k : Face M,colKernel (modeA k) 1 := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ M0]; linarith
  linarith

/-! ### End bound -/

/-- Uniform decay `G_a(m) ≤ (2/3)e^{-log 2·|m|}` for `a ≥ 3`. -/
theorem colKernel_uniform {a : ℝ} (ha : 3 ≤ a) (m : ℤ) :
    |colKernel a m| ≤ 2/3*Real.exp (-Real.log 2*|(m:ℝ)|) := by
  obtain ⟨r0,r1,rq⟩ := colRoot_props (a:=a) (by linarith)
  set r := colRoot a
  have rh : r ≤ 1/2 := by
    have : r*(a-r)=1 := by linarith
    by_contra h; push Not at h; nlinarith
  have D : 3/2 ≤ 1/r-r := by
    have : 2 ≤ 1/r := by rw [le_div_iff₀ r0]; linarith
    linarith
  rw [abs_of_nonneg (colKernel_nonneg (by linarith) m),colKernel]
  have e : Real.exp (-Real.log 2*|(m:ℝ)|)=(1/2)^m.natAbs := by
    rw [show |(m:ℝ)|=((m.natAbs:ℕ):ℝ) by rw [Nat.cast_natAbs,Int.cast_abs],
      show -Real.log 2*((m.natAbs:ℕ):ℝ)=((m.natAbs:ℕ):ℝ)*(-Real.log 2) by ring,
      Real.exp_nat_mul,Real.exp_neg,Real.exp_log two_pos,one_div]
  rw [e]
  have : r^m.natAbs ≤ (1/2)^m.natAbs := pow_le_pow_left₀ r0.le rh _
  rw [div_le_iff₀ (by linarith)]
  have h0 : (0:ℝ) ≤ (1/2)^m.natAbs := by positivity
  nlinarith

/-- **`V^{(0)}` is end-bounded**, uniformly in `n` and `M`. -/
theorem endPotential0_end (l : Fin (n+1)) :
    endPotential0 n M l ≤ 3*(2*(2/3)*Real.exp (Real.log 2)*geomZ (Real.log 2)*
      (Real.exp (-Real.log 2*((l:ℕ)+(l:ℕ)))+Real.exp (-Real.log 2*(2*(((n+1:ℕ):ℝ)-1)-(l:ℕ)-(l:ℕ))))) := by
  rw [endPotential0_modes]
  set E := 2*(2/3)*Real.exp (Real.log 2)*geomZ (Real.log 2)*
      (Real.exp (-Real.log 2*((l:ℕ)+(l:ℕ)))+Real.exp (-Real.log 2*(2*(((n+1:ℕ):ℝ)-1)-(l:ℕ)-(l:ℕ))))
  have b (k : Face M) : reflMat (colKernel (modeA k)) (n+1) l l-colKernel (modeA k) 0 ≤ E := by
    have := reflMat_end (N:=n+1) (Real.log_pos one_lt_two) (by norm_num : (0:ℝ) ≤ 2/3)
      (colKernel_uniform (modeA_range k).1) l l
    simp only [sub_self] at this
    exact (le_abs_self _).trans this
  have s := sum_le_sum (s:=univ) fun k (_ : k ∈ univ) => b k
  rw [sum_const,nsmul_eq_mul,card_univ] at s
  have c : (Fintype.card (Face M):ℝ)=(M:ℝ)^2 := by simp [ZMod.card]; ring
  rw [c] at s
  have M0 : (0:ℝ)<(M:ℝ)^2 := by have := NeZero.ne M; positivity
  have : 1/(M:ℝ)^2*(∑ k : Face M,(reflMat (colKernel (modeA k)) (n+1) l l-colKernel (modeA k) 0)) ≤ E := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ M0]; linarith
  linarith

end
end SlabHeat3D
