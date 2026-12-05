import SlabHeat3D.BareFrozenBlocks
import SlabHeat3D.BarePairLimit
import SlabHeat3D.BareIntegratedPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- On a fixed interval choose one finite time partition before
varying the volume. This does not assert a time tail on a finite torus. -/
theorem bare_integral_limit {ν L X : ℝ} (hν : 0<ν) (p : 0≤L) (hx : X ∈ Icc (0:ℝ) 1)
    (hm : Tendsto m atTop atTop) (T : ι → ScalarMode) (P : κ → ScalarMode) :
    Tendsto (fun n => ∫ t in Ioc 0 L,(∫ z,bareForceIntegrand ν (scalarPolynomial T)
      (scalarPolynomial P) X t z ∂energyNormal (SlabCoord (Site n (m n))))/
        (slabVolume n (m n):ℂ)) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*
        (∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix (scalarPolynomial P)) t (X,k)) ∂waveLaw)) := by
  let f := branchMatrix (scalarPolynomial P)
  let A := fun n => fixedBoard (n:=n) (M:=m n) (branchPolynomial P) X
  simp_rw [bare_polynomial_pair hν,←bare_diagonal_time hν L (bare_branch_cont P)]
  refine bare_pair_limit T X (fun n => periodicIntegral ν L (A n)) _
    (bare_integral_cont hν L (bare_branch_cont P)) ?_
  intro r rp
  obtain ⟨K,k,b⟩ := bare_board_bound P X
  obtain ⟨δ,⟨d,u,g⟩,w⟩ := ((shift_cost_small ν L K rp).and
    (bare_integral_approx hν p (bare_branch_cont P) r rp)).exists
  obtain ⟨α,fa,D,Z,U,v,h⟩ := shift_rule_exists hν p d
  letI := fa
  let G := shiftIntegralSymbol L D Z U v f
  have c (i j) : Continuous (fun x => G x i j) :=
    continuous_finset_sum _ fun a _ => continuous_const.mul
      ((bare_output_approx hν L (bare_branch_cont P) i j).polyCont D (U a) Z)
  refine ⟨fun n => shiftIntegral L D Z U v (A n),G,
    fun n => (shift_short_integral hν p d.le u h k (b n (m n))).trans g.le,c,?_,?_⟩
  · intro y i j
    rw [norm_sub_rev]
    exact (w h (X,y) hx i j).le
  · refine bare_fixed_wick hm T X ?_ ?_ c (shift_integral_reverse L D Z U v f)
    · intro i j
      exact rows_sum fun a => shift_rows_scale (bare_fixed_output_blocks hm D (U a) Z P X i j)
        (∫ t in Ioc 0 L,(v a t:ℂ))
    · intro n i j x y z
      exact sum_congr rfl fun a _ => congrArg (_ * ·)
        (bare_output_shift D (U a) Z (fixed_same_shift (branchPolynomial P) X) i j x y z)

end
end SlabHeat3D
