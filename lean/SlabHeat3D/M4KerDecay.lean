import SlabHeat3D.M4FlowLoc

/-!
# M4, le:dir-return: the kernel of a local weight decays integrably

The hypotheses `hg0`, `hC0` of `desc_rec_all_S`: for a weight whose physical coefficients decay
(`hSloc`), `physL1(S^Ta_{i'})\le2C_s(2(1+1/μ_s))^3` (`physL1_of_loc`), and so by `newKer_S_bound`
`‖K(SU(t))‖\le g_0(t)=L\,c_{mix}(1+|t|)^{-14/13}a^4σ^2` (`ker_decay_S`), continuous and integrable.
"after inserting one output S between physical columns the integrable maximal entry Cϱ(t) persists".
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem physL1_of_loc (U : Matrix I I ℝ) (w : J → ℝ) {Cs μs : ℝ} (hCs : 0 ≤ Cs) (hμs : 0<μs) (i : I)
    (h : ∀ q l,|physCoef U w q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    physL1 U w ≤ 2*(Cs*(2*(1+1/μs))^3) := by
  have hsum : ∑ l,Cs*Real.exp (-(μs*slabDistance i l)) ≤ Cs*(2*(1+1/μs))^3 := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCs
    simpa only [neg_mul] using slab_exponential_sum i hμs
  have h1 : ∑ l,|(U *ᵥ fun u => w (Sum.inl u)) l| ≤ Cs*(2*(1+1/μs))^3 :=
    (sum_le_sum fun l _ => by simpa [physCoef] using h false l).trans hsum
  have h2 : ∑ l,|w (Sum.inr l)| ≤ Cs*(2*(1+1/μs))^3 :=
    (sum_le_sum fun l _ => by simpa [physCoef] using h true l).trans hsum
  unfold physL1; linarith

/-- The decay profile of the kernel. -/
def kerG (L mc a σ : ℝ) (t : ℝ) : ℝ := (L*(mc*(1+|t|)^(-((14:ℝ)/13))))*(a^4*σ^2)

theorem kerG_cont (L mc a σ : ℝ) : Continuous (kerG L mc a σ) := by
  unfold kerG
  refine continuous_const.mul (continuous_const.mul ?_) |>.mul continuous_const
  have hp : ∀ t : ℝ,(1:ℝ)+|t| ≠ 0 := fun t => by positivity
  exact ((continuous_const (y:=(1:ℝ))).add continuous_abs).rpow_const fun t => Or.inl (hp t)

theorem kerG_le {L mc a σ : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) (t : ℝ) : kerG L mc a σ t ≤ L*mc*(a^4*σ^2) := by
  unfold kerG
  have h1 : (1+|t|)^(-((14:ℝ)/13)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)
  have h0 : 0 ≤ (1+|t|)^(-((14:ℝ)/13)) := by positivity
  have : 0 ≤ a^4*σ^2 := by positivity
  have : L*(mc*(1+|t|)^(-((14:ℝ)/13))) ≤ L*mc := by
    rw [← mul_assoc]; exact (mul_le_of_le_one_right (mul_nonneg hL hmc) h1)
  nlinarith

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The kernel of a local weight decays integrably** (`hg0`). -/
theorem ker_decay_S {C Tst : ℝ} (hc : 0<C)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Sl : Matrix J J ℝ} {σ Cs μs : ℝ} (hσ : 0 ≤ σ) (hSl : ‖Sl‖ ≤ σ) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Slᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l)))
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ Tst) :
    ‖(Matrix.of fun x y => newKer U⁻¹ (Sl*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤
      kerG (2*(Cs*(2*(1+1/μs))^3)) (mixedCost44 ν C) ‖(U)⁻¹‖ σ t := by
  have h := newKer_S_bound hν hε hs hc ht (fun u hu => decay u ⟨hu.1,hu.2.trans htT⟩) Sl hσ hSl
    (fun i' => physL1_of_loc U _ hCs hμs i' (hSloc i'))
  refine h.trans (le_of_eq ?_)
  unfold kerG markDecay; rw [abs_of_nonneg ht]

end
end SlabHeat3D
