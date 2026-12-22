import SlabHeat3D.M4ReadOneSlab
import SlabHeat3D.M4Slots

/-!
# M4: le:gr-read (i) on degree-`j` tensors

growing.tex, Lemma le:gr-read (i): `∫_0^n‖D_IU(t)^{⊗3}f‖²dt≤C‖f‖²`, "Extra
Hilbert labels on which everything acts as the identity are allowed."

`U(t)=e^{tC^T}` is the one-leg coefficient propagation; on a tensor it acts
on the marked slot `s k` as the one-leg operator of the matrix
`flowMat Cᵀ t` (`legOp`). The reading `D_I` is `read3` with the slab
columns `offCol`, stacked over the output site and the remaining legs. The
bound holds for every fixed value of the remaining labels by
`slab_gr_read_one` and is summed over them.
-/

namespace SlabHeat3D
open Matrix MeasureTheory intervalIntegral FiniteMin Tensor Function
open scoped BigOperators

noncomputable section

namespace FiniteMin
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The matrix of `e^{tA}`. -/
def flowMat (A : Matrix σ σ ℝ) (t : ℝ) : Matrix σ σ ℝ := Matrix.of fun a b => mflow A t (Pi.single b 1) a

/-- The transpose of the matrix of `e^{tAᵀ}` acts as `e^{tA}`. -/
theorem flowMat_transpose_mulVec (A : Matrix σ σ ℝ) (t : ℝ) (v : σ → ℝ) :
    (flowMat Aᵀ t)ᵀ *ᵥ v=mflow A t v := by
  funext b
  have h := mflow_dual Aᵀ t (Pi.single b 1) v
  rw [transpose_transpose] at h
  simp only [mulVec,dotProduct,transpose_apply,flowMat,of_apply]
  rw [show (∑ a,mflow Aᵀ t (Pi.single b 1) a*v a)=mflow Aᵀ t (Pi.single b 1) ⬝ᵥ v from rfl,h]
  simp [dotProduct,Pi.single_apply]

/-- The matrix of `e^{tA}` acts as `e^{tA}`. -/
theorem flowMat_mulVec (A : Matrix σ σ ℝ) (t : ℝ) (v : σ → ℝ) : flowMat A t *ᵥ v=mflow A t v := by
  have hv : v=∑ b,v b • (Pi.single b 1 : σ → ℝ) := by
    funext a; simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  funext a
  simp only [mulVec,dotProduct,flowMat,of_apply,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

end FiniteMin

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- **le:gr-read (i) on degree-`j` tensors**, with the remaining legs as extra
labels. -/
theorem slab_gr_read_ten {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (f : Ten J j) :
    ∫ t in (0)..N,∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (legOp (flowMat (energyDriftMatrix U)ᵀ t) (sl 0) (legOp (flowMat (energyDriftMatrix U)ᵀ t) (sl 1)
          (legOp (flowMat (energyDriftMatrix U)ᵀ t) (sl 2) f))) q^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*‖f‖^2 := by
  set c : Fin 3 → I → J → ℝ := fun k i => offCol U (p k) (τ k) i
  set g : (Rest sl → J) → (Fin 3 → J) → ℝ := fun ρ y => f.ofLp ((splitE sl hsl).symm (y,ρ))
  have e : ∀ t,∑ q,read3 sl hsl c
        (legOp (flowMat (energyDriftMatrix U)ᵀ t) (sl 0) (legOp (flowMat (energyDriftMatrix U)ᵀ t) (sl 1)
          (legOp (flowMat (energyDriftMatrix U)ᵀ t) (sl 2) f))) q^2=
      ∑ ρ,∑ i,(∑ y : Fin 3 → J,(∏ k,mflow (energyDriftMatrix U) t (c k i) (y k))*g ρ y)^2 := by
    intro t
    simp only [read3_three sl hsl c (fun _ => flowMat (energyDriftMatrix U)ᵀ t),flowMat_transpose_mulVec]
    exact read3_sq sl hsl _ f
  simp_rw [e]
  have hint : ∀ ρ,IntervalIntegrable
      (fun t => ∑ i,(∑ y : Fin 3 → J,(∏ k,mflow (energyDriftMatrix U) t (c k i) (y k))*g ρ y)^2) volume 0 N := by
    intro ρ
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_finset_sum _ fun i _ => (continuous_finset_sum _ fun y _ =>
      (continuous_finset_prod _ fun k _ => mflow_coord_continuous _ _ _).mul continuous_const).pow 2
  rw [intervalIntegral.integral_finset_sum fun ρ _ => hint ρ,norm_sq_splitE sl hsl f,Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ _ => ?_
  exact slab_gr_read_one hν hε hs hc hN decay p τ hτ (g ρ)

/-- **le:gr-read (i) on degree-`j` tensors, adjoint propagation**
`U(t)^*`, the one-leg operator of the transposed matrix (`legOp_adjoint`). -/
theorem slab_gr_read_ten_adj {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (f : Ten J j) :
    ∫ t in (0)..N,∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 0) (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 1)
          (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 2) f))) q^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*‖f‖^2 := by
  set c : Fin 3 → I → J → ℝ := fun k i => offCol U (p k) (τ k) i
  set g : (Rest sl → J) → (Fin 3 → J) → ℝ := fun ρ y => f.ofLp ((splitE sl hsl).symm (y,ρ))
  have e : ∀ t,∑ q,read3 sl hsl c
        (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 0) (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 1)
          (legOp (flowMat (energyDriftMatrix U)ᵀ t)ᵀ (sl 2) f))) q^2=
      ∑ ρ,∑ i,(∑ y : Fin 3 → J,(∏ k,mflow (energyDriftMatrix U)ᵀ t (c k i) (y k))*g ρ y)^2 := by
    intro t
    simp only [read3_three sl hsl c (fun _ => (flowMat (energyDriftMatrix U)ᵀ t)ᵀ),transpose_transpose,
      flowMat_mulVec]
    exact read3_sq sl hsl _ f
  simp_rw [e]
  have hint : ∀ ρ,IntervalIntegrable
      (fun t => ∑ i,(∑ y : Fin 3 → J,(∏ k,mflow (energyDriftMatrix U)ᵀ t (c k i) (y k))*g ρ y)^2) volume 0 N := by
    intro ρ
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_finset_sum _ fun i _ => (continuous_finset_sum _ fun y _ =>
      (continuous_finset_prod _ fun k _ => mflow_coord_continuous _ _ _).mul continuous_const).pow 2
  rw [intervalIntegral.integral_finset_sum fun ρ _ => hint ρ,norm_sq_splitE sl hsl f,Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ _ => ?_
  exact slab_gr_read_one_adj hν hε hs hc hN decay p τ hτ (g ρ)

end

end SlabHeat3D
