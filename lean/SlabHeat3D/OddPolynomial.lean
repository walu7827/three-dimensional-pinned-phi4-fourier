import SlabHeat3D.BranchProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- The scalar projection comes before both matrix projections in R12. -/
def oddSymbol (a : PacketPoint → ℂ) (x : PacketPoint) :=
  (a x-a (reflectWave x))/2

theorem odd_symbol_mirror (a : PacketPoint → ℂ) : MirrorOddSymbol (oddSymbol a) := by
  intro x _
  have e : reflectWave (reflectWave x)=x := by simp [reflectWave]
  rw [oddSymbol,oddSymbol,e]
  ring

theorem odd_symbol_cont {a : PacketPoint → ℂ} (ha : Continuous a) : Continuous (oddSymbol a) := by
  unfold oddSymbol reflectWave
  fun_prop

variable {ι : Type*} [Fintype ι]

def oddPolynomial (T : ι → ScalarMode) : ι ⊕ ι → ScalarMode :=
  Sum.elim (fun l => {T l with weight := (T l).weight/2})
    (fun l => {T l with weight := -(T l).weight/2, position := -(T l).position, normal := -(T l).normal})

theorem odd_polynomial_value (T : ι → ScalarMode) :
    scalarPolynomial (oddPolynomial T)=oddSymbol (scalarPolynomial T) := by
  funext x
  simp only [scalarPolynomial,oddPolynomial,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    oddSymbol,←sum_add_distrib,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro l _
  simp [scalarModeValue,reflectWave,unit_angle_reverse]
  ring

/-- The average with the conjugate map is exactly the projected Hessian.
No real-input restriction and no conjugation of the linear argument. -/
theorem real_version_eq (u : N → ℂ) (a : PacketPoint → ℂ) (i j : J) :
    (packetHessian u a i j+conj (packetHessian u (fun x => conj (a x)) i j))/2=
      packetHessian u a i j := by
  rw [packet_hessian_conjugate,starRingEnd_self_apply]
  ring

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
include hg hm

theorem odd_polynomial_limit (T : ι → ScalarMode) :
    Tendsto (fun n => normalizedHSSq (fun i j =>
      packetHessian (M:=m n) (wrappedWindow g n) (oddSymbol (scalarPolynomial T)) i j-
      slabQuantize (branchPolynomial (oddPolynomial T)) i j)) atTop (𝓝 0) := by
  rw [←odd_polynomial_value]
  exact projected_polynomial_limit g hg hm _ (by rw [odd_polynomial_value]; exact odd_symbol_mirror _)

end
end SlabHeat3D
