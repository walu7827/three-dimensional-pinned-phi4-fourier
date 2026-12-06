import SlabHeat3D.Marks215Read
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
local notation "Y" => (Fin d → J) × I
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- Sum over the momentum sites with both marks still present.
This avoids taking a separate offset supremum at each site. -/
theorem slice_marked215 (B : Mat) (D : G) (h : ℝ) (σ : Sh) (c : C₂)
    (e : MarkLayout k d) (x : ComplexSlots J (k+1)) :
    (∑ i,cMass (marked215 B D h σ c e (complexMomentumSlice x i)))≤
      cMass (marked215 B D h σ c (skipMark e) x) := by
  let f := marked215 B D h σ c (skipMark e) x
  have eq (i : I) (v : Fin d → J) (j : I) :
      marked215 B D h σ c e (complexMomentumSlice x i) (v,j)=f (slotCons (.inr i) v,j) := by
    simp only [f,marked215,pair215,complexMomentumSlice,put_skip]
  change _≤cMass f
  unfold cMass
  conv_rhs => rw [Fintype.sum_prod_type,sum_slot_head,Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le (by positivity)
  apply sum_le_sum; intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [eq]
  exact le_rfl

theorem slice_transfer215 (B : Mat) (D : G) {h u Z H : ℝ} (hp : 0≤H)
    (outer : outer215 B D h u Z) (σ : Sh) (c : C₂)
    (e : MarkLayout k d) (x : ComplexSlots J (k+1))
    (q : ∀ τ b,cLength (read193 τ B u (skipMark e) b x)≤H) :
    (∑ i,cMass (read193 σ B h e c (tensor214 D (complexMomentumSlice x i))))≤
      (‖D‖^d*(Z*H))^2 := by
  have z := outer (skipMark e) x hp q σ c
  have w := pow_le_pow_left₀ (coeff_nonneg _) z 2
  rw [c_length_sq] at w
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((slice_marked215 B D h σ c e x).trans w) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum; intro i _
  have a := pow_le_pow_left₀ (coeff_nonneg _) (transfer215 D B h σ c e (complexMomentumSlice x i)) 2
  rw [c_length_sq,mul_pow,c_length_sq] at a
  exact a

def oldSignal215 (B : Mat) (D : G) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    (w : ℝ → ℝ) (x : ℝ → ComplexSlots J (k+1)) (z : Y) (i : I) (t : ℝ) :=
  (w t:ℂ)*read193 σ B h e c
    (tensor214 (NormedSpace.exp (t • D)) (complexMomentumSlice (x t) i)) z

theorem old_mem215 (B : Mat) (D : G) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → ComplexSlots J (k+1)} (cx : Continuous x)
    (z : Y) (i : I) : MemLp (oldSignal215 B D h σ c e w x z i) 2 μ := by
  have q : Continuous (fun t => complexMomentumSlice (x t) i) :=
    continuous_pi fun u => (continuous_apply (slotCons (Sum.inr i : J) u)).comp cx
  have g : Continuous (oldSignal215 B D h σ c e w x z i) :=
    (Complex.continuous_ofReal.comp cw).mul ((continuous_apply z).comp
      ((readMap215 B h σ c e).continuous.comp (tensor_cont215 D q)))
  exact (memLp_two_iff_integrable_sq_norm g.aestronglyMeasurable).mpr
    ((g.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

end
end SlabHeat3D.EulerSum
