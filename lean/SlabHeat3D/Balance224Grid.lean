import SlabHeat3D.Transfer223Physical
import SlabHeat3D.Pos208Minimum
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
local notation "J" => SlabCoord I

variable {B ν ε ℓ : ℝ}
variable (p : 0<ν) {α δ : ℝ}
local notation "G" => Matrix J J ℝ
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)

open private action_sub206 from SlabHeat3D.Polar206Grid
open private const_action211 from SlabHeat3D.Poly211Grid

/-- The scalar supremum in (224), common to all boards. -/
def sup224 (p : 0<ν) := ‖(⟨loss208 ν,loss_cont208 p⟩ : C(SlabWave,ℝ))‖

theorem sup_pos224 : 0<sup224 p := by
  obtain ⟨x,h,_⟩ := minimum_loss208 p
  exact h.trans_le ((le_abs_self _).trans
    ((⟨loss208 ν,loss_cont208 p⟩ : C(SlabWave,ℝ)).norm_coe_le_norm x))

include p in
private theorem real224 (x : SlabWave) (i b : Bool) :
    conj (lossSymbol220 ν (-x) i b)=lossSymbol220 ν x i b := by
  have e := congrArg Complex.re (diagonal_real206 p x false false)
  simp [diagonal_form211 p,form211,spin206,real211] at e
  cases i <;> cases b <;> simp [lossSymbol220,loss208,e]

/-- Center the scalar multiplier on its range. Parseval keeps the
same bound on the board, without a sum over polarizations. -/
theorem centered224 : ‖Λ-(sup224 p/2) • (1:G)‖≤sup224 p/2 := by
  let r := sup224 p/2
  let A := Λ-r • (1:G)
  have rp : 0≤r := (half_pos (sup_pos224 p)).le
  have act := action_sub206 (n:=n) (M:=M)
    (F:=fun z => lossSymbol220 ν z.2)
    (sampled_action205 _ (real224 p)) (const_action211 r)
  have c (v : J → ℂ) : cLength (complexStiffness A *ᵥ v)≤r*cLength v := by
    apply coeff_of_square rp
    change cMass _≤_
    apply le_of_mul_le_mul_left _ (slab_volume_pos (n:=n) (M:=M))
    rw [←grid_pair_energy,mul_left_comm (slabVolume n M),←grid_pair_energy,mul_sum]
    refine sum_le_sum fun q _ => ?_
    let x := (gridPoint 0 q).2
    have hi : |loss208 ν x|≤sup224 p :=
      (⟨loss208 ν,loss_cont208 p⟩ : C(SlabWave,ℝ)).norm_coe_le_norm x
    have bd : |loss208 ν x-r|≤r := by
      unfold r
      obtain ⟨_,pos,lo⟩ := minimum_loss208 p
      have h := pos.trans_le (lo x)
      rw [abs_le] at hi ⊢
      constructor <;> linarith
    unfold cMass
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have e : gridPair (complexStiffness A *ᵥ v) q i=
        ((loss208 ν x-r:ℝ):ℂ)*gridPair v q i := by
      rw [show A=sampled205 (lossSymbol220 ν)-r • (1:G) from rfl,act]
      cases i <;> simp [lossSymbol220,Matrix.one_apply,x]
    rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) bd _) (sq_nonneg _)
  change ‖A‖≤r
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ rp
  intro x
  change ‖toLpLin 2 2 A x‖≤_
  rw [toLpLin_apply,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  have w := c (fun i => (x.ofLp i:ℂ))
  simpa only [cLength,cMass,mulVec,dotProduct,complexStiffness,Matrix.map_apply,
    Complex.ofRealHom_eq_coe,←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,WithLp.ofLp_toLp] using w

end
end SlabHeat3D.EulerSum
