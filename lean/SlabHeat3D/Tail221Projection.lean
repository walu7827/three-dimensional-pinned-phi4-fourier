import SlabHeat3D.Tail221Weights
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {B : ℝ}

local notation "G" => gibbs n M ν 1 ε
local notation "Y" => Lp ℂ 2 G
local notation "R" => project220 (M:=M) p a

/-- The real and imaginary projections used by the finite frame
together contract the original complex Gibbs norm. -/
theorem contraction221 (d : ℕ) (x : Y) : ‖R d x‖≤‖x‖ := by
  let re := Complex.reCLM.compLpL 2 G
  let im := Complex.imCLM.compLpL 2 G
  let emb := Complex.ofRealCLM.compLpL 2 G
  let P := gibbsGradeProjection (n:=n) (M:=M) p zero_le_one a d
  have eq (z : Y) (u v : Lp ℝ 2 G) (h : ∀ᵐ t ∂G,(z t).re=u t ∧ (z t).im=v t) :
      ‖z‖^2=‖u‖^2+‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
      L2.inner_def,L2.inner_def,L2.inner_def,
      ←integral_add (L2.integrable_inner (𝕜:=ℝ) u u) (L2.integrable_inner (𝕜:=ℝ) v v)]
    apply integral_congr_ae
    filter_upwards [h] with t ht
    simp only [real_inner_self_eq_norm_sq,Complex.sq_norm,Complex.normSq_apply,ht.1,ht.2,
      Real.norm_eq_abs,sq_abs]
    ring
  have i : ‖x‖^2=‖re x‖^2+‖im x‖^2 := by
    apply eq
    filter_upwards [Complex.reCLM.coeFn_compLpL x,Complex.imCLM.coeFn_compLpL x] with t u v
    exact ⟨u.symm,v.symm⟩
  have j : ‖R d x‖^2=‖P (re x)‖^2+‖P (im x)‖^2 := by
    apply eq
    change ∀ᵐ t ∂G,((emb (P (re x))+Complex.I • emb (P (im x))) t).re=_ ∧
      ((emb (P (re x))+Complex.I • emb (P (im x))) t).im=_
    filter_upwards [Lp.coeFn_add (emb (P (re x))) (Complex.I • emb (P (im x))),
      Lp.coeFn_smul Complex.I (emb (P (im x))),Complex.ofRealCLM.coeFn_compLpL (P (re x)),
      Complex.ofRealCLM.coeFn_compLpL (P (im x))] with t b c e f
    rw [b,Pi.add_apply,c,Pi.smul_apply]
    unfold emb
    rw [e,f]
    simp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [j,i]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2)

end
end SlabHeat3D.EulerSum
