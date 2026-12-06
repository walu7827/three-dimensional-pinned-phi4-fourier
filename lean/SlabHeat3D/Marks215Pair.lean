import SlabHeat3D.Birth215Physical
import SlabHeat3D.Read193Step
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}

/-- Transform only the marked rows. The complementary coordinates
are still available for the momentum slice of the previous layer. -/
def marked215 (B : Mat) (D : G) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d) (x : X) :=
  let f := fun r i j => ∑ z,readingRowAt B h (c r) (σ r i) z*D z j
  pair215 e x (f 0) (f 1)

/-- Sum both offset families before taking any slice in a free label.
This works on the extra factor alone or on the full propagator. -/
theorem marked_bound215 (B : Mat) (D Z : G) (h u : ℝ)
    (expand : ∀ b i j,(∑ z,readingRowAt B h b i z*D z j)=
      ∑ a : Bool,∑ v ∈ steps215 n M,weight215 Z b a i v*readingRowAt B u a (shift192 n M v i) j)
    (w : RelativeStep → ℝ) (wp : ∀ v,0≤w v) (ws : Summable w)
    (hw : ∀ b a i v,|weight215 Z b a i v|≤w v)
    (σ : Sh) (c : C₂) (e : MarkLayout k d) (x : X)
    {H : ℝ} (hp : 0≤H) (q : ∀ τ b,cLength (read193 τ B u e b x)≤H) :
    cLength (marked215 B D h σ c e x)≤(2*(∑' v,w v))^2*H := by
  let S := (Finset.univ : Finset Bool) ×ˢ steps215 n M
  let a := fun (r : Fin 2) (v : Bool × RelativeStep) (i : I) =>
    weight215 Z (c r) v.1 (σ r i) v.2
  let τ := fun (r : Fin 2) (v : Bool × RelativeStep) => (σ r).trans (shift192 n M v.2)
  let f := fun (r : Fin 2) (v : Bool × RelativeStep) (i : I) => readingRowAt B u v.1 (τ r v i)
  have eq (r : Fin 2) : (fun i j => ∑ z,readingRowAt B h (c r) (σ r i) z*D z j)=
      (fun i j => ∑ v ∈ S,a r v i*f r v i j) := by
    funext i j
    unfold S
    rw [expand,sum_product]
    rfl
  unfold marked215
  dsimp only
  rw [eq,eq]
  have mass : (∑ v ∈ S,w v.2)≤2*(∑' v,w v) := by
    unfold S
    rw [sum_product,Fintype.sum_bool,two_mul]
    exact add_le_add (ws.sum_le_tsum _ (fun i _ => wp i)) (ws.sum_le_tsum _ (fun i _ => wp i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun v _ => wp v.2) mass 2) hp)
  apply pair_mix215 S (fun v => w v.2) (fun v _ => wp v.2) (a 0) (a 1) (f 0) (f 1) e x
    (fun v _ i => hw (c 0) v.1 (σ 0 i) v.2) (fun v _ i => hw (c 1) v.1 (σ 1 i) v.2)
  intro v _ z _
  have g := q ![τ 0 v,τ 1 z] ![v.1,z.1]
  rw [←pair_read215] at g
  exact g

theorem tensor_mul215 (D E : G) (x : X) :
    tensor214 (D*E) x=tensor214 D (tensor214 E x) := by
  have eq (i j : Fin k → J) : tensorEntry (D*E) i j=∑ z,tensorEntry D i z*tensorEntry E z j := by
    simp only [tensorEntry,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]
  funext i
  simp only [tensor214,eq,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

end
end SlabHeat3D.EulerSum
