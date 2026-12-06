import SlabHeat3D.Triple213Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {n M : ℕ} [NeZero M] {B : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {k : ℕ}
local notation "X" => ComplexSlots J (k+3)
local notation "E" => (I → ComplexSlots J k)
local notation "V" => slabVolume n M
variable {C D : ℝ}
variable {x d : ℝ → (Site n M → ComplexSlots (SlabCoord (Site n M)) k)}
local notation "Mat" => Matrix I I ℝ
local notation "Rows" => Matrix I J ℝ

/-- Reindex the remaining tensor by the birth site and absorb the
fixed matrix entries and face masks before applying the three-row bound. -/
def shiftTail213 (u : RelativeStep) (w : I → ℂ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i => w i • z (shift192 n M u i)
      map_add' := by intro z t; funext i; simp [smul_add]
      map_smul' := by intro b z; funext i; simp only [Pi.smul_apply,RingHom.id_apply,smul_comm (w i) b] }

theorem shifted_time213 (hb : 0≤B) (h : tails213 B D x d)
    (u : RelativeStep) (w : I → ℂ) (cp : 0≤C) (v : ∀ i,‖w i‖≤C) :
    tails213 B (C^2*D) (shiftTail213 u w ∘ x) (shiftTail213 u w ∘ d) := by
  let f := shiftTail213 (k:=k) u w
  have b (z : E) : tailSize213 (f z)≤C*tailSize213 z := by
    have e : tailSize213 (z ∘ shift192 n M u)=tailSize213 z := by
      apply (sq_eq_sq₀ (stack_pos194 _) (stack_pos194 _)).mp
      rw [stack_layer194,stack_layer194]
      exact congrArg (· / V) (Equiv.sum_comp (shift192 n M u) (fun i => cMass (z i)))
    rw [←e]
    unfold tailSize213
    rw [←stack_mul194 cp]
    apply stack_mono194 (fun _ => layer_size_nonneg _)
    intro i
    change layerSize (w i • z (shift192 n M u i))≤_
    rw [smul_layer_size]
    exact mul_le_mul_of_nonneg_right (v i) (layer_size_nonneg _)
  have l (z : E) : 0≤tailSize213 (f z) := stack_pos194 _
  exact ⟨map_time213 f h.1,tail_integral213 hb (segment_l2 hb h.1.cont) h.2.1 l b,
    tail_integral213 hb h.1.vel h.2.2 l b⟩

def contactMap213 (B₀ F G₀ : Mat) (L : Rows) : E →L[ℝ] X :=
  let f : E →ₗ[ℂ] X :=
    { toFun := contact196 B₀ F G₀ L
      map_add' := by
        intro z t
        funext j
        simp only [contact196,Finset.sum_apply,attachLeg,Pi.add_apply,Pi.smul_apply,
          smul_eq_mul,mul_add,sum_add_distrib]
      map_smul' := by
        intro b z
        funext j
        simp only [contact196,Finset.sum_apply,attachLeg,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_sum,mul_left_comm b] }
  (symMap196.comp f).toContinuousLinearMap.restrictScalars ℝ

theorem shift_weight213 (r l : ℕ) (F G₀ : Mat) (L : Rows) (u v : RelativeStep)
    (b : Bool) (i : I) : ‖weight196 r l F G₀ L u v b i‖≤‖F‖*‖G₀‖*‖L‖ := by
  have entry {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix I ι ℝ) (j : I) (t : ι) :
      ‖(H j t:ℂ)‖≤‖H‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact entry192 (norm_nonneg H) (array192 (le_refl ‖H‖)) j t
  have mask (r : ℕ) (u : RelativeStep) (j : I) : ‖mask196 r u j‖≤1 := by
    unfold mask196
    split <;> simp
  simp only [weight196,legWeight196,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (mask _ _ _)).trans
    (mul_le_mul (entry F _ _) (entry G₀ _ _) (norm_nonneg _) (norm_nonneg _)))
    ((mul_le_of_le_one_left (norm_nonneg _) (mask _ _ _)).trans (entry L _ _))
    (by positivity) (by positivity)

def offsetMap213 (B₀ : Mat) (r l : ℕ) (F G₀ : Mat) (L : Rows)
    (u v : RelativeStep) (b : Bool) : E →L[ℝ] X :=
  (marked213 B₀ (shift192 n M v ∘ shift192 n M u) b).comp
    (shiftTail213 u (weight196 r l F G₀ L u v b))

theorem contact_sum213 (B₀ : Mat) {r l : ℕ} {F : Mat} (G₀ : Mat) {L : Rows}
    (hf : range192 r F) (hl : near192 id site192 l L) :
    contactMap213 (k:=k) B₀ F G₀ (oldRow192 B₀ L)=
      ∑ u ∈ box192 r,∑ v ∈ box192 l,∑ b,offsetMap213 B₀ r l F G₀ L u v b := by
  apply ContinuousLinearMap.ext
  intro z
  change symMap196 (contact196 B₀ F G₀ (oldRow192 B₀ L) z)=_
  simp only [contact_expand196 B₀ G₀ z hf hl,map_sum,ContinuousLinearMap.sum_apply]
  rfl

end
end SlabHeat3D.EulerSum
