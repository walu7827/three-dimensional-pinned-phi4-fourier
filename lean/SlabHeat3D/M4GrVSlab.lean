import SlabHeat3D.M4GrV
import SlabHeat3D.SingleLegFrame

/-!
# M4: Lemma le:gr-V for the slab drift

The abstract `Tensor.gr_V` is instantiated with the slab's energy-coordinate
drift `C=energyDriftMatrix U` (`U` the Hartree energy root) and the paper's
readings `a_i=D_H^{-1}P_q^Te_i=energyPositionRow U⁻¹ i`.

Inputs proven here:
* `U` is symmetric and `C+C^T=-2Γ_p` with `Γ_p=diag(0,friction)≥0`
  ("the real part of `C^T` is minus the face momentum projection");
* the uniform bound `|U x|²≤(ν²+3ε/ν²+12g)|x|²`, hence `‖(C^T)_r‖≤c₀`;
* the reading bound `∑_i(a_i·w)²≤ν^{-2}|w|²`.

Paper gap (growing.tex, proof of le:gr-V): "Each reading has operator norm
at most one". In energy coordinates the reading `a_i^Tx=q_i` has
`∑_iq_i²≤ν^{-2}|x|²` (`physical_position_analysis`); the norm is `≤1` only
when `ν≥1`. Impact: none beyond constants — `𝖣_{rl}` is `ν^{-4}` times
the pair operator of the rescaled readings `νa_i`, so the lemma holds with
`ε` replaced by `ε/ν⁴` in both conditions.
-/

namespace SlabHeat3D
open Matrix Finset Function
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### Scaling the readings -/

namespace Tensor
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ} {I : Type*} [Fintype I]

theorem qm_scale (s : ℝ) (v : J → ℝ) : qm (fun c => s*v c)=(s^2) • qm v := by
  ext c d; simp [qm]; ring

theorem pairD_scale (s : ℝ) (a : I → J → ℝ) (r l : Fin j) :
    pairD (fun i c => s*a i c) r l=(s^4) • pairD a r l := by
  simp only [pairD,qm_scale,legOp_smul,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  ext K : 1
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  ring_nf

theorem mOp_scale (s ε : ℝ) (a : I → J → ℝ) :
    mOp (j:=j) (fun i c => s*a i c) ε=mOp a (s^4*ε) := by
  simp only [mOp,dSum,pairD_scale,← smul_sum,smul_smul]; ring_nf

theorem bOp_scale (s ε : ℝ) (a : I → J → ℝ) (A : Matrix J J ℝ) :
    bOp (j:=j) (fun i c => s*a i c) A ε=bOp a A (s^4*ε) := by
  simp only [bOp,pOp,pairD_scale,smul_smul]
  congr 1
  simp only [ContinuousLinearMap.smul_comp,← smul_sum,smul_smul]; ring_nf

end Tensor

/-! ### The slab inputs -/

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem sum_inj_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) (hf : Injective f)
    (w : Y → ℝ) (hw : ∀ y,0 ≤ w y) : ∑ x,w (f x) ≤ ∑ y,w y := by
  rw [← sum_image (fun x _ y _ h => hf h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hw y

theorem diff_sq_sum {X : Type*} [Fintype X] (u w : X → ℝ) :
    ∑ x,(u x-w x)^2 ≤ 2*∑ x,u x^2+2*∑ x,w x^2 := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (u x+w x)]

/-- Each site meets at most six bonds: `|∇q|²≤12|q|²`. -/
theorem incidence_sq_le (q : Field n M) :
    ∑ e,((slabIncidence *ᵥ q) e)^2 ≤ 12*∑ i,q i^2 := by
  simp only [slab_incidence_apply,Fintype.sum_sum_type,slabBondEnds]
  have hq : ∀ i,0 ≤ q i^2 := fun i => sq_nonneg _
  have h1 := diff_sq_sum (fun x : Fin n × Face M => q (x.1.succ,x.2)) (fun x => q (x.1.castSucc,x.2))
  have h2 := diff_sq_sum (fun i : I => q (i.1,shiftY i.2)) q
  have h3 := diff_sq_sum (fun i : I => q (i.1,shiftZ i.2)) q
  have i1 := sum_inj_le (fun x : Fin n × Face M => ((x.1.succ,x.2) : I))
    (fun x y h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.succ_injective _ h.1) h.2) _ hq
  have i2 := sum_inj_le (fun x : Fin n × Face M => ((x.1.castSucc,x.2) : I))
    (fun x y h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.castSucc_injective _ h.1) h.2) _ hq
  have i3 := sum_inj_le (fun i : I => ((i.1,shiftY i.2) : I))
    (fun x y h => by
      simp only [Prod.mk.injEq,shiftY] at h
      exact Prod.ext h.1 (Prod.ext (add_right_cancel h.2.1) h.2.2)) _ hq
  have i4 := sum_inj_le (fun i : I => ((i.1,shiftZ i.2) : I))
    (fun x y h => by
      simp only [Prod.mk.injEq,shiftZ] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (add_right_cancel h.2.2))) _ hq
  simp only at i1 i2 i3 i4
  linarith

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

/-- The uniform stiffness constant `K=ν²+3ε/ν²+12g`. -/
def stiffK (ν g ε : ℝ) : ℝ := ν^2+3*ε*(1/ν^2)+12*g

theorem root_symm : Uᵀ=U := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (physical_energy_root_posDef (n:=n) (M:=M) hν hg hε hs).isHermitian.eq

/-- **`|Ux|²≤K|x|²`.** -/
theorem root_sq_le (x : Field n M) : ∑ i,((U *ᵥ x) i)^2 ≤ stiffK ν g ε*∑ i,x i^2 := by
  have e : ∑ i,((U *ᵥ x) i)^2=x ⬝ᵥ (physicalHartree n M hν hg hε hs *ᵥ x) := by
    rw [← physical_energy_root_square hν hg hε hs,← mulVec_mulVec,dotProduct_mulVec,
      ← mulVec_transpose,root_symm hν hg hε hs]
    simp [dotProduct,sq]
  rw [e,physicalHartree,hartree_bilinear]
  have hv := (physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs).1
  have h1 : ∑ i,(ν^2+3*ε*hartreeProfile n M hν hg hε hs i)*x i*x i ≤ (ν^2+3*ε*(1/ν^2))*∑ i,x i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := (hv i).2
    have : 3*ε*hartreeProfile n M hν hg hε hs i ≤ 3*ε*(1/ν^2) := by gcongr
    nlinarith [sq_nonneg (x i)]
  have h2 : (slabIncidence *ᵥ x) ⬝ᵥ (slabIncidence *ᵥ x) ≤ 12*∑ i,x i^2 := by
    have := incidence_sq_le x
    simpa [dotProduct,sq] using this
  have h3 := mul_le_mul_of_nonneg_left h2 hg
  unfold stiffK; nlinarith

theorem slabFriction_le (i : I) : friction i ≤ 2 := by
  unfold friction; split_ifs <;> norm_num

theorem slabFriction_nonneg (i : I) : 0 ≤ friction i := by
  unfold friction; split_ifs <;> norm_num

/-- The transposed drift acts by `(q,p)↦(-Up,Uq-Γp)`. -/
theorem driftT_apply (v : J → ℝ) :
    (energyDriftMatrix U)ᵀ *ᵥ v=Sum.elim (-(U *ᵥ fun i => v (.inr i)))
      (U *ᵥ (fun i => v (.inl i))-fun i => friction i*v (.inr i)) := by
  rw [energyDriftMatrix,fromBlocks_transpose,fromBlocks_mulVec]
  funext c; cases c <;>
    simp [transpose_neg,root_symm hν hg hε hs,neg_mulVec,mulVec_diagonal,sub_eq_add_neg] <;> rfl

/-- **`|C^Tv|²≤(2K+8)|v|²`.** -/
theorem driftT_sq_le (v : J → ℝ) :
    ∑ c,((energyDriftMatrix U)ᵀ *ᵥ v) c^2 ≤ (2*stiffK ν g ε+8)*∑ c,v c^2 := by
  rw [driftT_apply hν hg hε hs,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Pi.sub_apply,neg_sq]
  set p : Field n M := fun i => v (.inr i)
  set q : Field n M := fun i => v (.inl i)
  have hp := root_sq_le hν hg hε hs p
  have hq := root_sq_le hν hg hε hs q
  have hd := diff_sq_sum (U *ᵥ q) (fun i => friction i*p i)
  have hf : ∑ i,(friction i*p i)^2 ≤ 4*∑ i,p i^2 := by
    rw [mul_sum]; refine sum_le_sum fun i _ => ?_
    have := slabFriction_le i; have := slabFriction_nonneg i
    have h4 : friction i^2 ≤ 4 := by nlinarith
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (p i))]
  have hK : 0 ≤ stiffK ν g ε := by unfold stiffK; positivity
  have hp0 : 0 ≤ ∑ i,p i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hq0 : 0 ≤ ∑ i,q i^2 := sum_nonneg fun _ _ => sq_nonneg _
  change ∑ i,((U *ᵥ p) i)^2+∑ i,((U *ᵥ q) i-friction i*p i)^2 ≤ _*(∑ i,q i^2+∑ i,p i^2)
  nlinarith [mul_nonneg hK hp0,mul_nonneg hK hq0]

/-- **The real part of `C^T` is `-Γ_p`.** -/
theorem driftT_symm_part :
    (energyDriftMatrix U)ᵀ+((energyDriftMatrix U)ᵀ)ᵀ=
      -(2:ℝ) • Matrix.diagonal (Sum.elim (fun _ : I => (0:ℝ)) friction) := by
  rw [transpose_transpose,energyDriftMatrix,fromBlocks_transpose,fromBlocks_add,← fromBlocks_diagonal,
    fromBlocks_smul]
  simp [transpose_neg,root_symm hν hg hε hs,diagonal_transpose]
  ext i k; simp [diagonal_apply]; split_ifs <;> ring

/-- The rescaled readings `νa_i`. -/
def slabReading (i : I) : J → ℝ := fun c => ν*energyPositionRow U⁻¹ i c

theorem slabReading_bessel (w : J → ℝ) :
    ∑ i,(∑ c,slabReading hν hg hε hs i c*w c)^2 ≤ ∑ c,w c^2 := by
  have h := physical_position_analysis hν hg hε hs w
  unfold legMass at h
  have e : ∀ i,(∑ c,slabReading hν hg hε hs i c*w c)^2=ν^2*(energyPositionRow U⁻¹ i ⬝ᵥ w)^2 := by
    intro i; simp only [slabReading,mul_assoc,← mul_sum,dotProduct]; ring
  rw [sum_congr rfl fun i _ => e i,← mul_sum]
  have hν2 : 0<ν^2 := by positivity
  calc ν^2*∑ i,(energyPositionRow U⁻¹ i ⬝ᵥ w)^2 ≤ ν^2*((1/ν^2)*∑ c,w c^2) := by gcongr
    _ = _ := by field_simp

/-- **Lemma le:gr-V for the slab**, with the paper's readings
`a_i=energyPositionRow U⁻¹ i`, `M=I-3ε∑𝖣_{ab}` and `𝖡_j=𝖢_j+ε𝖯_j` built
from `C^T`. If `ε≥0` and `6(ε/ν⁴)N≤1` (`N≤j²` marked pairs), then for `t≥0`
`‖e^{t𝖡_j}K‖²≤2exp(72(ε/ν⁴)²N²c₀t)‖K‖²`, `c₀=√(2K+8)`. -/
theorem slab_gr_V {j : ℕ} (hεN : 6*(ε/ν^4)*(Tensor.pairs j).card ≤ 1) (K : Tensor.Ten J j) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • Tensor.bOp (fun i => energyPositionRow U⁻¹ i) (energyDriftMatrix U)ᵀ ε) K‖^2 ≤
      2*Real.exp (2*(36*(ε/ν^4)^2*(Tensor.pairs j).card^2*Real.sqrt (2*stiffK ν g ε+8))*t)*‖K‖^2 := by
  have ea : (fun i => energyPositionRow U⁻¹ i)=fun i c => ν⁻¹*slabReading hν hg hε hs i c := by
    funext i c; simp only [slabReading,← mul_assoc,inv_mul_cancel₀ hν.ne',one_mul]
  have es : ν⁻¹^4*ε=ε/ν^4 := by rw [inv_pow,inv_mul_eq_div]
  rw [ea,Tensor.bOp_scale,es]
  have hK : 0 ≤ 2*stiffK ν g ε+8 := by unfold stiffK; positivity
  refine Tensor.gr_V _ _ (Sum.inl (0,(0,0))) (slabReading_bessel hν hg hε hs)
    (Sum.elim (fun _ : I => (0:ℝ)) friction) (fun c => ?_) (driftT_symm_part hν hg hε hs)
    (Real.sqrt_nonneg _) (fun r y => ?_) (by positivity) hεN K ht
  · cases c
    · exact le_rfl
    · exact slabFriction_nonneg _
  · refine Tensor.norm_legOp_le _ r (Real.sqrt_nonneg _) (fun v => ?_) y
    rw [Real.sq_sqrt hK]
    have := driftT_sq_le hν hg hε hs v
    simpa [mulVec,dotProduct] using this

/-- **le:gr-V in the paper's form** `‖V_j(t)‖+‖V_j(t)^*‖≤C`: both norms are at
most `√2·exp(36(ε/ν⁴)²N²c₀t)`, which is bounded for `t≤h` once
`(ε/ν⁴)²N²h≤c` (implied by the paper's `ε²h(j+1)^6≤c`, as `N≤j²`). -/
theorem slab_gr_V_op {j : ℕ} (hεN : 6*(ε/ν^4)*(Tensor.pairs j).card ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let V := NormedSpace.exp (t • Tensor.bOp (j:=j) (fun i => energyPositionRow U⁻¹ i) (energyDriftMatrix U)ᵀ ε)
    let b := Real.sqrt 2*Real.exp ((36*(ε/ν^4)^2*(Tensor.pairs j).card^2*Real.sqrt (2*stiffK ν g ε+8))*t)
    ‖V‖ ≤ b ∧ ‖ContinuousLinearMap.adjoint V‖ ≤ b := by
  intro V b
  have hb : 0 ≤ b := by positivity
  have h : ‖V‖ ≤ b := by
    refine ContinuousLinearMap.opNorm_le_bound _ hb fun K => ?_
    have h1 := slab_gr_V hν hg hε hs hεN K ht
    have e : 2*Real.exp (2*(36*(ε/ν^4)^2*(Tensor.pairs j).card^2*Real.sqrt (2*stiffK ν g ε+8))*t)*‖K‖^2=
        (b*‖K‖)^2 := by
      simp only [b,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h1
  exact ⟨h,by rw [LinearIsometryEquiv.norm_map]; exact h⟩

end
end SlabHeat3D
