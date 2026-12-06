import SlabHeat3D.Read192Replace
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S

open MeasureTheory
variable {k : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)

variable {d : ℕ} {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem instant_cont192 (sh : Sh) (B : Mat) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (X : ComplexSlots J k) :
    Continuous (fun t => size193 sh B 0 e c (propagateSlots B t X)) := by
  have h := propagated_read_cont193 sh B 0 e c X
  unfold size193 cLength cMass
  fun_prop

/-- Split the actual weighted integral at D. The short term is bounded
on a fixed interval and the late term retains its complex weight. -/
theorem short192 (sh : Sh) (B : Mat) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (X : ComplexSlots J k) {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1) (D : ℝ) :
    size193 sh B 0 e c (layerIntegral B R w X)≤
      (∫ t in Icc (0:ℝ) D,size193 sh B 0 e c (propagateSlots B t X))+
      size193 sh B 0 e c (layerIntegral B R ((Ioi D).indicator w) X) := by
  let Y := fun t => read193 sh B 0 e c (propagateSlots B t X)
  let T := Iic D ∩ Icc (0:ℝ) R
  have sub : T ⊆ Icc (0:ℝ) D := fun _ ht => ⟨ht.2.1,ht.1⟩
  have i (z) : Integrable (fun t => w t*Y t z) μ :=
    (weighted_cont_mem hw (propagated_read_cont193 sh B 0 e c X z)).integrable (by norm_num)
  let Z := fun z => ∫ t in Iic D,w t*Y t z ∂μ
  have eq : read193 sh B 0 e c (layerIntegral B R w X)=Z+
      read193 sh B 0 e c (layerIntegral B R ((Ioi D).indicator w) X) := by
    funext z
    rw [Pi.add_apply,layer_read193 sh B hw,layer_read193 sh B (hw.indicator measurableSet_Ioi)]
    have a := integral_add_compl (s:=Iic D) measurableSet_Iic (i z)
    rw [compl_Iic,←integral_indicator measurableSet_Ioi] at a
    have b : (Ioi D).indicator (fun t => w t*Y t z)=fun t => (Ioi D).indicator w t*Y t z := by
      funext t
      by_cases h : t ∈ Ioi D <;> simp [Set.indicator,h]
    rw [b] at a
    exact a.symm
  have cont : Continuous (fun t => cLength (Y t)) := by
    have h := propagated_read_cont193 sh B 0 e c X
    unfold cLength cMass Y
    fun_prop
  have hb : IntegrableOn (fun t => cLength (Y t)) (Icc (0:ℝ) D) volume :=
    cont.continuousOn.integrableOn_compact isCompact_Icc
  have hi : Integrable (fun t => cLength (Y t)) (Measure.restrict μ (Iic D)) := by
    rw [Measure.restrict_restrict measurableSet_Iic]
    exact hb.mono_set sub
  have b : cLength Z≤∫ t in Iic D,cLength (Y t) ∂μ := by
    apply length_integral_le (fun z => (i z).restrict) hi
    filter_upwards [ae_mono Measure.restrict_le_self unit] with t h
    rw [length_mul]
    exact mul_le_of_le_one_left (coeff_nonneg _) h
  rw [Measure.restrict_restrict measurableSet_Iic] at b
  have v := b.trans (setIntegral_mono_set hb (ae_of_all _ fun t => coeff_nonneg _)
    (show T ≤ᵐ[volume] Icc (0:ℝ) D from ae_of_all _ fun t => @sub t))
  unfold size193
  rw [eq,integral_div]
  refine (div_le_div_of_nonneg_right (coeff_add _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_right v (Real.sqrt_nonneg _)) le_rfl

end
end SlabHeat3D.EulerSum
