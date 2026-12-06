import SlabHeat3D.Near196Box
import SlabHeat3D.Near196Read
import SlabHeat3D.Near196Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable {k : ℕ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include scale in
theorem board196 (hb : 0≤B) (η : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∃ f : ComplexSlots (Jₙ n) (k+1) →ₗ[ℂ] ℂ,∀ K,
      bracket196 p (a n) s B η K=f K ∧ ‖f K‖≤readCost196 B (k+1)*layerSize K := by
  have h := (coupling198 a scale).mul_const
    (Real.exp (fullGradeExponent ν 1*(((k+1:ℕ):ℝ)+1)^4))
  rw [zero_mul] at h
  filter_upwards [fourth_boards p a scale,h.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/10))]
    with n b sm
  exact ⟨b.1,linear196 p (a n) b.1 b.2 hb η sm⟩

private theorem weight_bound196 {n M : ℕ} [NeZero M] (r d : ℕ)
    (F G : Matrix (Site n M) (Site n M) ℝ) (L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ)
    (u v : RelativeStep) (b : Bool) (j : Site n M) :
    ‖weight196 r d F G L u v b j‖≤‖F‖*‖G‖*‖L‖ := by
  have mask (t : ℕ) (x : RelativeStep) (i : Site n M) : ‖mask196 t x i‖≤1 := by
    unfold mask196
    split <;> simp
  have entry {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix (Site n M) Y ℝ)
      (i : Site n M) (j : Y) : ‖(A i j:ℂ)‖≤‖A‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact entry192 (norm_nonneg A) (array192 (le_refl ‖A‖)) i j
  simp only [weight196,legWeight196,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (mask _ _ _)).trans
    (mul_le_mul (entry F _ _) (entry G _ _) (norm_nonneg _) (norm_nonneg _)))
    ((mul_le_of_le_one_left (norm_nonneg _) (mask _ _ _)).trans (entry L _ _))
    (by positivity) (by positivity)

include scale hd aspect in
theorem finite196 (hb : 0≤B) (η : ℝ) (r d : ℕ)
    (F G : ∀ n,3*ε n<ν^4 → Matrix (Site n (m n)) (Site n (m n)) ℝ)
    (L : ∀ n,3*ε n<ν^4 → Matrix (Site n (m n)) (SlabCoord (Site n (m n))) ℝ)
    (H : ∀ n,3*ε n<ν^4 → Site n (m n) → ComplexSlots (SlabCoord (Site n (m n))) k)
    {C T : ℝ} (cp : 0≤C)
    (bound : ∀ᶠ n in atTop,∀ s,range192 r (F n s) ∧ near192 id site192 d (L n s) ∧
      ‖F n s‖*‖G n s‖*‖L n s‖≤C ∧ stack194 (fun i => layerSize (H n s i))≤T) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then bracket196 p (a n) s B η
      (contact196 (W n s) (F n s) (G n s) (oldRow192 (W n s) (L n s)) (H n s)) else 0)
      atTop (𝓝 0) := by
  let f := fun u v b n => if s : 3*ε n<ν^4 then bracket196 p (a n) s B η
    (shifted196 (W n s) r d (F n s) (G n s) (L n s) (H n s) u v b) else 0
  have lim (u v : RelativeStep) (b : Bool) : Tendsto (f u v b) atTop (𝓝 0) := by
    refine weighted_offset196 p a scale hd aspect hb η
      (fun n => shift192 n (m n) v ∘ shift192 n (m n) u) (fun _ => b)
      (fun n s => weight196 r d (F n s) (G n s) (L n s) u v b)
      (fun n s j => H n s (shift192 n (m n) u j)) (L:=T^2) cp ?_
    filter_upwards [bound] with n h
    intro s
    obtain ⟨_,_,e,z⟩ := h s
    refine ⟨fun j => (weight_bound196 _ _ _ _ _ _ _ _ j).trans e,?_⟩
    rw [Equiv.sum_comp (shift192 n (m n) u) (fun i => cMass (H n s i)),←stack_layer194]
    exact pow_le_pow_left₀ (stack_pos194 _) z 2
  have t := tendsto_finset_sum (box192 r) fun u _ => tendsto_finset_sum (box192 d) fun v _ =>
    tendsto_finset_sum univ fun b _ => lim u v b
  simp only [sum_const_zero] at t
  refine t.congr' ?_
  filter_upwards [bound,board196 (m:=m) p a scale hb η (k+2)] with n h g
  obtain ⟨s,P,z⟩ := g
  obtain ⟨fr,ll,_,_⟩ := h s
  simp only [f,dif_pos s,contact_expand196 _ _ _ fr ll,fun K => (z K).1,map_sum]

end
end SlabHeat3D.EulerSum
