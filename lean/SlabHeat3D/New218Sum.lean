import SlabHeat3D.New218Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Y" => ComplexSlots J (k+3)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval

open Classical
variable {B : ℝ}

private theorem read_sum218 (hn : 0<n) (hb : 0≤B) {ι : Type} (u : Finset ι)
    (f : ι → ℝ → Y) (c : ∀ i,Continuous (f i)) :
    read218 p a s B (fun r => ∑ i ∈ u,f i r)=∑ i ∈ u,read218 p a s B (f i) := by
  induction u using Finset.induction_on with
  | empty =>
    simpa using read_smul218 (k:=k) (M:=M) p a s hn B 0 (fun _ => 0)
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    rw [read_add218 p a s hn hb (c i) (show Continuous (fun r => ∑ j ∈ u,f j r) from
      continuous_finset_sum _ fun j _ => c j),ih]

def pairReal218 (k : ℕ) : ℝ := 3*(((k:ℝ)+1)*((k+3).factorial:ℝ)⁻¹)
def countPair218 (k : ℕ) : ℝ := |pairReal218 k| *
  ∑ e : LegPair (k+3),∑ _σ ∈ univ.filter (fun σ => latest196 σ e),(1:ℝ)

/-- Restore the exact permutation average and multiplicities of (216)
and (194) before estimating the surviving finite sum. -/
theorem sum_clock218 (hn : 0<n) (hb : 0≤B) {y : ℝ → Y} (cy : Continuous y) {δ : ℝ}
    (q : ∀ (e : LegPair (k+3)) (σ : Pm),latest196 σ e →
      ‖read218 p a s B (leg218 W σ e ∘ y)‖≤δ) :
    ‖read218 p a s B (part218 W k latest196 ∘ y)‖≤countPair218 k*δ := by
  let f := fun (e : LegPair (k+3)) (σ : Pm) => leg218 W σ e ∘ y
  let u := fun e : LegPair (k+3) => univ.filter (fun σ => latest196 σ e)
  let g := fun e r => ∑ σ ∈ u e,f e σ r
  have c (e σ) : Continuous (f e σ) := (leg218 W σ e).continuous.comp cy
  have cg (e) : Continuous (g e) := continuous_finset_sum _ fun σ _ => c e σ
  have eq : part218 W k latest196 ∘ y=fun r => pairReal218 k • ∑ e,g e r := by
    funext r
    rw [Function.comp_apply,part_apply218]
    have h : pairFactor218 k=(pairReal218 k:ℂ) := by
      simp [pairFactor218,pairReal218,permWeight197]
    rw [h,Complex.coe_smul]
    rfl
  rw [eq,read_smul218 p a s hn,read_sum218 p a s hn hb univ g cg,norm_smul,
    Real.norm_eq_abs,countPair218,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  unfold g
  rw [read_sum218 p a s hn hb (u e) (f e) (c e),Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ hσ => ?_)
  rw [one_mul]
  exact q e σ (mem_filter.mp hσ).2

end
end SlabHeat3D.EulerSum
