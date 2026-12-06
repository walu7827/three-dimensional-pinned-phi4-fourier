import SlabHeat3D.Bulk205Blocks
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

include p in
theorem link_cos205 (t : ℝ) (k : SlabWave) :
    link205 ν t (0,k)=
      (Real.cos (t*bareFrequency ν (0,k)):ℂ)/(bareFrequency ν (0,k):ℂ)^2 := by
  rw [link205,bare_position_link p]
  simp only [bareWeightedLeg,legPhase,waveSign,if_true,Bool.false_eq_true,if_false,
    one_mul,neg_one_mul,Complex.ofReal_cos,Complex.cos,Complex.ofReal_mul,Complex.ofReal_neg]
  ring_nf

private def readGrid205 (v : J → ℂ) (k : SlabGrid n M) (i : Bool) : G →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => gridPair (complexStiffness A *ᵥ v) k i
    map_add' := by
      intro A B
      simp only [gridPair,gridTransform,mulVec,dotProduct,complexStiffness,Matrix.map_apply,
        Matrix.add_apply,map_add,add_mul,mul_add,sum_add_distrib]
    map_smul' := by
      intro c A
      simp only [gridPair,gridTransform,mulVec,dotProduct,complexStiffness,Matrix.map_apply,
        Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Complex.real_smul,map_mul,
        mul_assoc,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ (c:ℂ) _
  }

include p in
/-- Exact finite-grid action at fixed cutoff, before comparing h on the
sampled infinite lattice. The cube is in displacement, before transforming. -/
theorem grid_cut205 (T : ℝ) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (periodicCut205 ν T) *ᵥ v) k i=
      if i then -6*(∫ t in Icc (0:ℝ) T,gridCube205 ν t k*
        (∑ j,bareFlowSymbol ν t (gridPoint 0 k) true j*gridPair v k j))
      else 6*(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*(gridCube205 ν 0 k*gridPair v k true) := by
  let L := readGrid205 v k i
  change L (periodicCut205 ν T)=_
  rw [periodicCut205,map_sub,map_smul,map_smul,←L.integral_comp_comm (periodic_cont205 p).integrableOn_Icc]
  have a : L (periodicKernel205 ν 0 false)=_ := static_grid205 p v k i
  have b (t : ℝ) : L (periodicReturn205 ν t)=_ := return_grid205 p t v k i
  simp_rw [a,b]
  cases i <;> simp [Complex.real_smul,mul_assoc]

end
end SlabHeat3D.EulerSum
