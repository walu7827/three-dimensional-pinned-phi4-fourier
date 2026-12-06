import SlabHeat3D.BulkInputComparison
import SlabHeat3D.ReflectedEnergyLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) {B : ℝ} (hb : 0≤B) (η : ℝ)
local notation "A" => (fun n => bulkHessian (U n) (packetHessian (wrappedWindow g n) f) B (η/n))
include scale hm hg hf hb

/-- R13 (113), with the original smooth test in (111). First fix the
comparison polynomial as in R6 (51). The translation approximation to
the input has been removed on both sides of the comparison. -/
theorem smooth_bulk_hs {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    let D := fun x i j => branchMatrix (reflectedBulkSymbol ν B η f) x i j-slabSymbol P x i j
    Integrable (matrixEnergyDensity D) frameLaw ∧
      Tendsto (fun n => normalizedHSSq (fun i j => A n i j-slabQuantize P i j))
        atTop (𝓝 (matrixSymbolEnergy D)) := by
  intro D
  obtain ⟨T,C,_,v,b,l⟩ := strip_odd_input f hf
  let F := fun j => oddSymbol (scalarPolynomial (T j).terms)
  let H : ℕ → BoardMatrices m := fun j n => bulkHessian (U n) (oddTranslation (T j)) B (η/n)
  let Q : BoardMatrices m := fun _ => slabQuantize P
  have t := fun j => reflected_translation_hs hν he hs scale hm (T j) hb η P
  obtain ⟨i,d⟩ := reflected_energy_limit hν hb η
    (F:=F) (fun _ => odd_symbol_cont (scalar_polynomial_cont _)) b l P
    (polynomial_hs_limit g hg hm P).1 (fun j => (t j).1)
  choose r e a using (fun j => bulk_input_error hν he hs g hg hm f hf hb η (T j))
  have z := ((v.const_sub (symbolClass f)).norm.const_mul (Real.sqrt 2)).const_mul B
  rw [sub_self,norm_zero,mul_zero,mul_zero] at z
  have u := bulk_distance_limit A Q H r (fun j => (t j).2.sqrt) e a d.sqrt z
  refine ⟨i,?_⟩
  have w := u.pow 2
  simpa only [hsDistance,Real.sq_sqrt (normalized_hs_nonneg _),
    Real.sq_sqrt (matrix_energy_nonneg _)] using w

end
end SlabHeat3D
