import SlabHeat3D.Local215Read
import SlabHeat3D.Read193Layout
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "Y" => (Fin d → J) × I
local notation "Row" => I → J → ℝ

/-- Mark the two read slots, keeping every complementary label. -/
def pair215 (e : MarkLayout k d) (x : X) (f g : Row) (z : Y) :=
  ∑ b : Fin 2 → J,((f z.2 (b 0):ℂ)*g z.2 (b 1))*x (putMarks e b z.1)

theorem pair_read215 (U : Mat) (h : ℝ) (σ : Sh) (c : Fin 2 → Bool)
    (e : MarkLayout k d) (x : X) :
    pair215 e x (fun i => readingRowAt U h (c 0) (σ 0 i))
      (fun i => readingRowAt U h (c 1) (σ 1 i))=read193 σ U h e c x := by
  funext z
  simp only [pair215,read193,readWeight193,Fin.prod_univ_two,Complex.ofReal_mul]

private theorem mix215 {α Z : Type} [Fintype Z] (S : Finset α)
    (f : α → Z → ℂ) (w : α → Z → ℝ) (b : α → ℝ) (D : ℝ)
    (h : ∀ i ∈ S,∀ z,|w i z|≤b i) (g : ∀ i ∈ S,0≤b i)
    (q : ∀ i ∈ S,cLength (f i)≤D) :
    cLength (fun z => ∑ i ∈ S,(w i z:ℂ)*f i z)≤(∑ i ∈ S,b i)*D := by
  let y := fun i z => (w i z:ℂ)*f i z
  have e : (fun z => ∑ i ∈ S,(w i z:ℂ)*f i z)=∑ i ∈ S,y i := by
    funext z; rw [Finset.sum_apply]
  rw [e,coeff_length,WithLp.toLp_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [←coeff_length]
  refine le_trans (coeff_of_square (x:=y i) (y:=f i) (g i hi) ?_)
    (mul_le_mul_of_nonneg_left (q i hi) (g i hi))
  rw [cMass,mul_sum]
  apply sum_le_sum; intro z _
  simp only [y,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i hi z) 2) (sq_nonneg _)

/-- Two independent offset sums cost their total weights, with no
factor for the number of sites or the number of represented offsets. -/
theorem pair_mix215 {α : Type} (S : Finset α) (b : α → ℝ) (bp : ∀ u ∈ S,0≤b u)
    (w v : α → I → ℝ) (f g : α → Row) (e : MarkLayout k d) (x : X)
    (hw : ∀ u ∈ S,∀ i,|w u i|≤b u) (hv : ∀ u ∈ S,∀ i,|v u i|≤b u)
    {D : ℝ} (q : ∀ u ∈ S,∀ r ∈ S,cLength (pair215 e x (f u) (g r))≤D) :
    cLength (pair215 e x (fun i j => ∑ u ∈ S,w u i*f u i j)
      (fun i j => ∑ r ∈ S,v r i*g r i j))≤(∑ u ∈ S,b u)^2*D := by
  let G₀ := fun (i : I) (j : J) => ∑ r ∈ S,v r i*g r i j
  have a : pair215 e x (fun i j => ∑ u ∈ S,w u i*f u i j) G₀=
      fun z => ∑ u ∈ S,(w u z.2:ℂ)*pair215 e x (f u) G₀ z := by
    funext z
    simp only [pair215,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  have c (u : α) : pair215 e x (f u) G₀=
      fun z => ∑ r ∈ S,(v r z.2:ℂ)*pair215 e x (f u) (g r) z := by
    funext z
    simp only [pair215,G₀,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  change cLength (pair215 e x _ G₀) ≤ _
  rw [a,sq,mul_assoc]
  apply mix215 S (fun u => pair215 e x (f u) G₀) (fun u z => w u z.2) b _ (fun u hu z => hw u hu z.2) bp
  intro u hu
  rw [c]
  exact mix215 S (fun r => pair215 e x (f u) (g r)) (fun r z => v r z.2) b _ (fun r hr z => hv r hr z.2) bp (q u hu)

end
end SlabHeat3D.EulerSum
