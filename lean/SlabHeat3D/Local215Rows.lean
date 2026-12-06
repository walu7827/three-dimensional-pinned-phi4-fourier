import SlabHeat3D.WeightedRows
import SlabHeat3D.Read192Roots
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ι : Type} [Fintype ι]
local notation "G" => Matrix ι ι ℝ
variable {d : ι → ι → ℝ} {t L R : ℝ} {A B : Matrix ι ι ℝ}

/-- Both absolute sums use distance from the fixed index. -/
def rows215 (d : ι → ι → ℝ) (t : ℝ) (A : G) (L : ℝ) : Prop :=
  ∀ i,(∑ j,|A i j| *Real.exp (t*d i j))≤L

def both215 (d : ι → ι → ℝ) (t : ℝ) (A : G) (L : ℝ) : Prop :=
  0≤L ∧ rows215 d t A L ∧ rows215 d t Aᵀ L

theorem both215.mono (h : both215 d t A L) (e : L≤R) : both215 d t A R :=
  ⟨h.1.trans e,fun i => (h.2.1 i).trans e,fun i => (h.2.2 i).trans e⟩

theorem both215.transpose (h : both215 d t A L) : both215 d t Aᵀ L :=
  ⟨h.1,h.2.2,h.2.1⟩

private theorem add_rows215 (h : rows215 d t A L) (g : rows215 d t B R) :
    rows215 d t (A+B) (L+R) := by
  intro i
  refine le_trans ?_ (add_le_add (h i) (g i))
  rw [←sum_add_distrib]
  apply sum_le_sum; intro j _
  rw [Matrix.add_apply,←add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

theorem both215.add (h : both215 d t A L) (g : both215 d t B R) :
    both215 d t (A+B) (L+R) :=
  ⟨add_nonneg h.1 g.1,add_rows215 h.2.1 g.2.1,add_rows215 h.2.2 g.2.2⟩

private theorem scale_rows215 (h : rows215 d t A L) (v : ℝ) :
    rows215 d t (v • A) (|v| *L) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (abs_nonneg v))
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,mul_sum,mul_assoc,le_refl]

theorem both215.scale (h : both215 d t A L) (v : ℝ) : both215 d t (v • A) (|v| *L) :=
  ⟨mul_nonneg (abs_nonneg _) h.1,scale_rows215 h.2.1 v,scale_rows215 h.2.2 v⟩

theorem both215.neg (h : both215 d t A L) : both215 d t (-A) L := by
  simpa using h.scale (-1)

theorem both215.entry (h : both215 d t A L) (i j : ι) :
    |A i j|≤L*Real.exp (-t*d i j) := by
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact (single_le_sum (f:=fun k => |A i k| *Real.exp (t*d i k))
    (fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (mem_univ j)).trans (h.2.1 i)

variable [DecidableEq ι]

theorem one215 (z : ∀ i,d i i=0) : both215 d t (1:G) 1 := by
  have h : rows215 d t (1:G) 1 := by
    intro i
    simp [Matrix.one_apply,apply_ite abs,ite_mul,z]
  exact ⟨zero_le_one,h,by rwa [transpose_one]⟩

variable (tri : ∀ i j k,d i k≤d i j+d j k) (tp : 0≤t)
include tri tp

omit [DecidableEq ι] in
private theorem mul_rows215 (rp : 0≤R) (h : rows215 d t A L) (g : rows215 d t B R) :
    rows215 d t (A*B) (L*R) := by
  let X := Matrix.of fun i j => |A i j|
  let Y := Matrix.of fun i j => |B i j|
  intro i
  refine le_trans ?_ ((weighted_row_mul d tri tp (A:=X) (B:=Y)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _) g i).trans
      (mul_le_mul_of_nonneg_right (h i) rp))
  apply sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simpa only [abs_mul] using (abs_sum_le_sum_abs (fun k => A i k*B k j) univ)

omit [DecidableEq ι] in
theorem both215.mul (h : both215 d t A L) (g : both215 d t B R) :
    both215 d t (A*B) (L*R) := by
  refine ⟨mul_nonneg h.1 g.1,mul_rows215 tri tp g.1 h.2.1 g.2.1,?_⟩
  rw [transpose_mul,mul_comm L]
  exact mul_rows215 tri tp h.1 g.2.2 h.2.2

end
end SlabHeat3D.EulerSum
