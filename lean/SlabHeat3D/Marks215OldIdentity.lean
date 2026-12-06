import SlabHeat3D.Marks215Slice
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
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- Two old marks leave the three new positions intact. Keep the
common reading site among the complementary labels of (167). -/
theorem old_identity215 (B : Mat) (D : G) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → ComplexSlots J (k+1)} (cx : Continuous x) :
    let f := fun t i => NormedSpace.exp (t • D) *ᵥ energyPositionRow B⁻¹ i
    let z := mixed215 (oldSignal215 B D h σ c e w x) f f f
    cLength (read193 σ B h (skipMark (skipMark (skipMark e))) c
      (∫ t,w t • tensor214 (NormedSpace.exp (t • D)) (rawRise B⁻¹ (x t)) ∂μ))=
      cLength (fun y => ∫ t,z y t ∂μ) := by
  intro f z
  let b := fun t i => tensor214 (NormedSpace.exp (t • D)) (complexMomentumSlice (x t) i)
  let E := skipMark (skipMark (skipMark e))
  have q (t : ℝ) (j : I) :
      (fun v => read193 σ B h E c
        (tensor214 (NormedSpace.exp (t • D)) (rawRise B⁻¹ (x t))) (v,j))=
        ∑ i,attachThree (f t i) (fun v => read193 σ B h e c (b t i) (v,j)) := by
    rw [tensor_raw215,timed_read_sum193]
    apply sum_congr rfl; intro i _
    unfold E attachThree
    rw [timed_read_attach193,timed_read_attach193,timed_read_attach193]
  rw [cLength,cLength,read_three_mass,triple_mass215]
  congr 1
  apply sum_congr rfl; intro v _
  congr 1; funext u
  rw [read_int215 B h σ c _ (tensor_cont215 D (raw_cont215 B⁻¹ cx)) cw]
  apply integral_congr_ae; filter_upwards with t
  have a := congrFun (q t v.2) (slotCons u.1 (slotCons u.2.1 (slotCons u.2.2 v.1)))
  dsimp only [E] at a
  rw [a]
  simp only [z,mixed215,oldSignal215,b,Finset.sum_apply,attachThree,attachLeg,
    slot_head_cons,slot_tail_cons,mul_sum]
  exact sum_congr rfl fun _ _ => by ac_rfl

end
end SlabHeat3D.EulerSum
