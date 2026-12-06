import SlabHeat3D.Force152Frame
import SlabHeat3D.Error152Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

def highRead152 (T ξ : ℝ) (A : J → J → ℂ) :=
  (ε:ℂ)*sourceRead ν 1 ε T ξ (fourthInput U (forceHessian152 p a s (Matrix.of A) T ξ))

def lowRead152 (T : ℝ) (A : ℝ → J → J → ℂ) (η : ℝ) :=
  -(ε:ℂ)*sourceRead ν 1 ε T (η/n) (forceLow152 p a s (Matrix.of (A η)) T (η/n))

theorem interior152_split (hn : 0<n) {T : ℝ} (ht : 0≤T) (A : ℝ → J → J → ℂ) (η : ℝ) :
    interior152 p a s T A η=lowRead152 p a s T A η+
      (errorRead152 p a s T (η/n) (A η)-highRead152 p a s T (η/n) (A η)) := by
  have r : forceLow152 p a s (Matrix.of (A η)) T (η/n) ∈ phasePolys n M 4 :=
    phase_polys_mono (show 2≤4 by decide) (wick_tensor_mem _ _ _)
  dsimp only [interior152,errorRead152,lowRead152,highRead152]
  rw [forceSplit152,(oscillatory_reads p a hn ht _).add (fourth_input_poly p a s _) r]
  ring

theorem forceHessian152_mix (T ξ : ℝ) (A D : Mat) (c d : ℂ) :
    forceHessian152 p a s (c • A+d • D) T ξ=
      c • forceHessian152 p a s A T ξ+d • forceHessian152 p a s D T ξ := by
  unfold forceHessian152
  rw [rawQ152_mix]
  have e (X Y : Mat) : odd152 (c • X+d • Y)=c • odd152 X+d • odd152 Y := by
    ext i j
    simp only [odd152,of_apply,packetOdd,packetSym,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [e]
  unfold hessian152
  simp only [transpose_add,transpose_smul]
  rw [add_add_add_comm,←smul_add,←smul_add,Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem highRead152_mix (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
    (A D : J → J → ℂ) (c d : ℂ) :
    highRead152 p a s T ξ (c • A+d • D)=
      c*highRead152 p a s T ξ A+d*highRead152 p a s T ξ D := by
  have e : Matrix.of (c • A+d • D)=c • Matrix.of A+d • Matrix.of D := rfl
  simp only [highRead152,e,forceHessian152_mix,fourth_input_read p a s _
    (oscillatory_reads p a hn ht ξ),Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  ring

theorem highRead152_meas (hn : 0<n) {T : ℝ} (ht : 0≤T)
    {A : ℝ → J → J → ℂ} (m : ∀ i j,Measurable (fun η => A η i j)) :
    Measurable (fun η => highRead152 p a s T (η/n) (A η)) := by
  have t (b e) : Measurable (fun η => rawQ152 p a s (Matrix.of (A η)) T (η/n) b e) := by
    simp only [rawQ152,collect152,Matrix.sum_apply]
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact ((coeffPoint152_meas p a s m j.1 (pairedTail j.1 j.2)
      (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1)) b e).stronglyMeasurable.integral_prod_right'
        (ν:=volume.restrict (Icc 0 T))).measurable
  have u := chartRead152_meas p a s t
  simp only [highRead152,fourth_input_read p a s _ (oscillatory_reads p a hn ht _)]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun b _ => (u (.inr i) b).neg.mul
      (fixed42_measurable p a T (phase_polys_growth (fourth_row_poly p a s _ _)).1.continuous))

end
end SlabHeat3D.EulerSum
