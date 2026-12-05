import SlabHeat3D.BareWickTrace
import SlabHeat3D.BareFixedTrace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem fixed_trace_pair (hm : Tendsto m atTop atTop) (T : ι → ScalarMode)
    (X : ℝ) {A : ∀ n,Matrix (E n) (E n) ℂ} {f : Sym}
    (a : HasBlocks A (fun z => f (X,z.2))) (s : ∀ n,SameShift (A n))
    (c : ∀ i j,Continuous (fun z => f z i j)) :
    Tendsto (fun n => perSiteTrace (fixedBoard (branchPolynomial T) X*A n)) atTop
      (𝓝 (∫ k : SlabWave,bareTrace (scalarPolynomial T) f (X,k) ∂waveLaw)) := by
  have b := blocks_mul (fixed_blocks (branchPolynomial T) X) a
  have v (i) : Continuous (fun k : SlabWave =>
      (Matrix.of (slabSymbol (branchPolynomial T) (X,k))*f (X,k)) i i) := by
    simp only [Matrix.mul_apply,Matrix.of_apply]
    exact continuous_finset_sum _ fun j _ =>
      ((slab_symbol_continuous _ i j).comp (continuous_const.prodMk continuous_id)).mul
        ((c j i).comp (continuous_const.prodMk continuous_id))
  have t := fixed_trace_limit hm b (fun n => same_shift_mul (fixed_same_shift _ _) (s n)) v
  simpa only [Matrix.mul_apply,branch_polynomial_symbol,bareTrace] using t

/-- R9 (77) for a fixed polynomial approximation of the frozen output.
Both traces have the same size limit. The two polarizations then pay
the remaining half. Neither matrix slot is conjugated. -/
theorem fixed_wick_limit (hm : Tendsto m atTop atTop) (T : ι → ScalarMode)
    (Q : κ → SlabMode) (X : ℝ) {f : Sym} (eq : ∀ x i j,slabSymbol Q x i j=f x i j)
    (sym : ∀ x i j,f (reverseWave x) j i=f x i j) :
    Tendsto (fun n => normalWickPair (n:=n) (M:=m n)
      (fixedBoard (branchPolynomial T) X) (fixedBoard Q X)) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*barePolarRead f true (X,k) ∂waveLaw)) := by
  have c (i j) : Continuous (fun x => f x i j) := by
    simp_rw [←eq]
    exact slab_symbol_continuous _ _ _
  have a : HasBlocks (m:=m) (fun _ => fixedBoard Q X) (fun z => f (X,z.2)) := by
    intro i j
    simp_rw [←eq]
    exact fixed_blocks Q X i j
  have b : HasBlocks (m:=m) (fun _ => (fixedBoard Q X)ᵀ) (fun z => f (X,z.2)) := by
    intro i j
    have e (z : PacketPoint) : f (X,(reverseWave z).2) j i=f (X,z.2) i j :=
      sym (X,z.2) i j
    simpa only [Matrix.transpose_apply,e] using blocks_transpose a i j
  have u := fixed_trace_pair hm T X a (fun _ => fixed_same_shift _ _) c
  have v := fixed_trace_pair hm T X b (fun _ => same_shift_transpose (fixed_same_shift _ _)) c
  have g : Integrable (fun k => scalarPolynomial T (X,k)*barePolarRead f true (X,k)) waveLaw :=
    bare_wave_integrable (((scalar_polynomial_cont T).mul (bare_polar_cont c true)).comp
      (continuous_const.prodMk continuous_id))
  simp_rw [normal_wick_trace]
  rw [←bare_trace_read sym _ _ g]
  convert (u.add v).const_mul (1/4:ℂ) using 2
  ring

end
end SlabHeat3D
