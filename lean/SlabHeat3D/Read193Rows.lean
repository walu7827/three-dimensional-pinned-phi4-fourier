import SlabHeat3D.Layer191Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- The two rows may be shifted separately. For a fixed displacement we
restrict the common site to valid slab pairs after the norm estimate. -/
def readWeight193 (σ : Sh) (B : Mat) (h : ℝ) (c : Fin 2 → Bool) (i : I) (b : Fin 2 → J) :=
  ∏ r,readingRowAt B h (c r) (σ r i) (b r)

def read193 (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) (z : (Fin d → J) × I) :=
  ∑ b,(readWeight193 σ B h c z.2 b:ℂ)*K (putMarks e b z.1)

theorem read_weight_shift193 (σ : Sh) (B : Mat) (t h : ℝ) (c : Fin 2 → Bool) (i : I) (b : Fin 2 → J) :
    (readWeight193 σ B (t+h) c i b:ℂ)=
      ∑ a,(readWeight193 σ B h c i a:ℂ)*(tensorEntry (coefficientEntry B t) a b:ℂ) := by
  rw [sum_two_coordinates]
  simp only [readWeight193,tensorEntry,Fin.prod_univ_two,reading_row_add,Complex.ofReal_mul,
    Complex.ofReal_sum,Matrix.cons_val_zero,Matrix.cons_val_one,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

/-- Read two legs after a full propagation. Their time becomes t+h.
Exactly the d complementary legs are propagated for time t. -/
theorem timed_read_propagate193 (σ : Sh) (B : Mat) (t h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J k) (v : Fin d → J) (i : I) :
    read193 σ B h e c (propagateSlots B t K) (v,i)=
      propagateSlots B t (fun w => read193 σ B (t+h) e c K (w,i)) v := by
  have x (a : Fin 2 → J) : propagateSlots B t K (putMarks e a v)=
      ∑ w,∑ b,(tensorEntry (coefficientEntry B t) a b:ℂ)*
        (tensorEntry (coefficientEntry B t) v w:ℂ)*K (putMarks e b w) := by
    rw [propagateSlots,sum_marks e,sum_comm]
    simp only [tensor_marks,Complex.ofReal_mul]
  simp only [read193,x,read_weight_shift193,mul_sum,sum_mul]
  rw [propagateSlots,sum_comm]
  apply sum_congr rfl; intro w _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro b _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem timed_read_attach193 (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (a : J → ℝ) (K : ComplexSlots J k) (j : I) :
    (fun v => read193 σ B h (skipMark e) c (attachLeg a K) (v,j))=
      attachLeg a (fun v => read193 σ B h e c K (v,j)) := by
  funext v
  rw [←cons_tail_eta v]
  simp only [read193,put_skip,attachLeg,slot_head_cons,slot_tail_cons,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem timed_read_momentum193 (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (i j : I) (v : Fin d → J) :
    read193 σ B h e c (complexMomentumSlice K i) (v,j)=
      read193 σ B h (skipMark e) c K (slotCons (.inr i) v,j) := by
  simp only [read193,complexMomentumSlice,put_skip]

/-- The two old marks survive the replacement of the first momentum
slot by three new positions. The site j of the marks stays free. -/
def inheritedTail193 (σ : Sh) (B : Mat) (t h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (i j : I) :=
  propagateSlots B t (fun v => read193 σ B (t+h) (skipMark e) c K (slotCons (.inr i) v,j))

theorem timed_read_sum193 (σ : Sh) {X : Type*} [Fintype X] (B : Mat) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : X → ComplexSlots J k) (j : I) :
    (fun v => read193 σ B h e c (∑ i,K i) (v,j))=
      ∑ i,fun v => read193 σ B h e c (K i) (v,j) := by
  funext v; simp only [read193,sum_apply,mul_sum]
  exact sum_comm

theorem layer_read193 (σ : Sh) (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (K : ComplexSlots J k) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (z : (Fin d → J) × I) :
    read193 σ B h e c (layerIntegral B R w K) z=
      ∫ t,w t*read193 σ B h e c (propagateSlots B t K) z ∂μ := by
  have p (v : Fin k → J) : Continuous (fun t => propagateSlots B t K v) := by
    have a := coefficient_cont B
    unfold propagateSlots tensorEntry
    fun_prop
  have g (v : Fin k → J) : Integrable (fun t => w t*propagateSlots B t K v) μ :=
    (weighted_cont_mem hw (p v)).integrable (by norm_num)
  have a (v : Fin k → J) : layerIntegral B R w K v=∫ t,w t*propagateSlots B t K v ∂μ :=
    eval_integral (f:=fun t => w t • propagateSlots B t K) g v
  unfold read193
  simp_rw [a,←integral_const_mul]
  rw [←integral_finset_sum _ (fun b _ => (g (putMarks e b z.1)).const_mul
    (readWeight193 σ B h c z.2 b:ℂ))]
  apply integral_congr_ae; filter_upwards with t
  rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
end
end SlabHeat3D.EulerSum
