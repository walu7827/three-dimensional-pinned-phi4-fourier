import SlabHeat3D.Down220Clock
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
local notation "X" => ComplexSlots J (k+2)
local notation "Y" => ComplexSlots J (k+4)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "N" => (n:ℝ)
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+2:ℕ):ℝ)+1)^4)≤1/10)
open scoped ContDiff Interval

variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B
local notation "L" => ContinuousLinearMap.comp (project220 (M:=M) p a k) (generatorMap213 (k:=k+2) p a s)
local notation "D" => down218 W (k+1)

/-- Common use of the first two lines of (218) in (220).
Take y=0 for the initial layer and y=ε times the return for a
positive layer. Keep the sign of the actual descending block. -/
theorem join_descent220 (hn : 0<n) (hb : 0≤B) (small : budget)
    {x v : ℝ → Y} {y z : ℝ → X}
    (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    (cz : Continuous z) (dy : ∀ r,HasDerivAt y (z r) r) :
    ‖N • F (L ∘ x)+(N*ε) • F (Z ∘ y)‖≤
      ‖N • F (defect220 p a s k ∘ x)‖+
      (N*ε)*(gradeCost220 B*gradeH1218 B (fun r => D (x r)+y r)) := by
  have cx := continuous_iff_continuousAt.mpr (fun r => (dx r).continuousAt)
  have cy := continuous_iff_continuousAt.mpr (fun r => (dy r).continuousAt)
  let u := fun r => D (x r)+y r
  have eq : N • F (L ∘ x)+(N*ε) • F (Z ∘ y)=
      N • F (defect220 p a s k ∘ x)+(N*ε) • F (Z ∘ u) := by
    have h : defect220 p a s k ∘ x=(L ∘ x)-ε • (Z ∘ D ∘ x) := rfl
    have j : Z ∘ u=(Z ∘ D ∘ x)+(Z ∘ y) := funext fun r => (Z).map_add (D (x r)) (y r)
    have c := (Z).continuous.comp ((D).continuous.comp cx)
    have ce : Continuous (ε • (Z ∘ D ∘ x)) := c.const_smul ε
    rw [h,j,slab_read_sub p zero_le_one a hn hb
      ((L).continuous.comp cx).continuousOn ce.continuousOn,
      slab_read_smul p zero_le_one a hn,slab_read_add p zero_le_one a hn hb c.continuousOn
        ((Z).continuous.comp cy).continuousOn,smul_sub,smul_smul,smul_add]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (grade_clock220 p a s hn hb small
    (((D).continuous.comp cv).add cz)
    (fun r => ((D).hasFDerivAt.comp_hasDerivAt r (dx r)).add (dy r))) (by positivity)

def tolerance220 (ℓ B δ : ℝ) := (δ/2)/((|ℓ|+1)*gradeCost220 B+1)

theorem tolerance_pos220 (ℓ B : ℝ) {δ : ℝ} (dp : 0<δ) : 0<tolerance220 ℓ B δ := by
  unfold tolerance220 gradeCost220
  positivity

include a in
theorem pay220 {ℓ δ x y : ℝ} (dp : 0<δ) (scale : N*ε^2≤|ℓ|+1)
    (h : x≤δ/2) (q : y≤tolerance220 ℓ B δ*ε) :
    x+(N*ε)*(gradeCost220 B*y)≤δ := by
  have cp : 0≤gradeCost220 B := Real.sqrt_nonneg _
  have tp := tolerance_pos220 ℓ B dp
  have eq : ((|ℓ|+1)*gradeCost220 B+1)*tolerance220 ℓ B δ=δ/2 :=
    mul_div_cancel₀ _ (by positivity)
  refine (add_le_add h ?_).trans_eq (add_halves δ)
  calc
    _ ≤ (N*ε)*(gradeCost220 B*(tolerance220 ℓ B δ*ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q cp) (by positivity)
    _ = (N*ε^2*gradeCost220 B)*tolerance220 ℓ B δ := by ring
    _ ≤ ((|ℓ|+1)*gradeCost220 B+1)*tolerance220 ℓ B δ :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right scale cp).trans
        (le_add_of_nonneg_right zero_le_one)) tp.le
    _ = _ := eq

end
end SlabHeat3D.EulerSum
