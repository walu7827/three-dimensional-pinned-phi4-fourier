import SlabHeat3D.Pos208Cut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {k : FreeWaves}

include p in
theorem weighted_cut208 (C : RegularCollisionChart ν k) :
    ∃ (K : Set FreeWaves) (f : FreeWaves → ℝ),IsCompact K ∧ K ⊆ collisionPatch C ∧
      Continuous f ∧ Function.support f ⊆ K ∧ (∀ w,f w ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ w,f w≤density208 ν w) ∧ 0<f k := by
  obtain ⟨K,g,i,b,c,s,h,z⟩ := cutoff208 C
  refine ⟨K,fun w => g w*min (density208 ν w) 1,i,b,
    c.mul ((density_cont208 p).min continuous_const),?_,fun w => ?_,fun w => ?_,?_⟩
  · intro w hw
    exact s (show g w≠0 from left_ne_zero_of_mul hw)
  · have a := le_min (density_pos208 p w).le zero_le_one
    exact ⟨mul_nonneg (h w).1 a,mul_le_one₀ (h w).2 a (min_le_right _ _)⟩
  · exact (mul_le_of_le_one_left (le_min (density_pos208 p w).le zero_le_one)
      (h w).2).trans (min_le_left _ _)
  · simp only [z,one_mul]
    exact lt_min (density_pos208 p k) zero_lt_one

include p in
/-- A positive graph density on an eight-dimensional ball. The phase
coordinate is zero and the first wave is still a free parameter. -/
theorem graph_ball208 (C : RegularCollisionChart ν k) (q : collisionPhase ν k=0)
    {K : Set FreeWaves} {f : FreeWaves → ℝ} (i : IsCompact K) (b : K ⊆ collisionPatch C)
    (c : Continuous f) (s : Function.support f ⊆ K) (h : 0<f k) :
    ∃ r d : ℝ,0<r ∧ 0<d ∧ ∀ z ∈ Metric.ball (0:CollisionBase) r,
      d≤collisionGraphTest C f (0,z) := by
  have a : C.e 0=0 := by
    rw [C.eq,graphPhase,Function.comp_apply,map_zero]
    simp [collisionChart,torusAngles,show ((0,0,0):SlabWave)=0 from rfl,q]
  have v : (0:CollisionBox) ∈ C.e.target := a ▸ C.e.map_source C.center
  have e : C.e.symm 0=0 := by simpa only [a] using C.e.left_inv C.center
  let F := fun z : CollisionBase => collisionGraphTest C f (0,z)
  have t : 0<F 0 := by
    change 0<collisionGraphTest C f 0
    rw [collisionGraphTest,Set.indicator_of_mem v,e]
    have y : graphWave k C.E 0=k := by
      simp [graphWave,shiftWaves,torusAngles,show ((0,0,0):SlabWave)=0 from rfl]
    rw [y]
    exact div_pos h (abs_pos.mpr (C.regular 0 C.center))
  have u : Continuous F := (collision_graph_test_continuous p C f c i b s).1.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp
    (u.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self t)))
  exact ⟨r,F 0/2,hr,half_pos t,fun _ hz => (show F 0/2<_ from m hz).le⟩

theorem graph_outer208 (C : RegularCollisionChart ν k) (e : C.E=axes208)
    (f : FreeWaves → ℝ) (g : SlabWave → ℝ) (z : CollisionBase) :
    collisionGraphTest C (fun w => f w*g w.1) (0,z)=
      collisionGraphTest C f (0,z)*g (k.1+torusAngles z.2.1) := by
  unfold collisionGraphTest
  by_cases h : (0,z) ∈ C.e.target
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    simp only [outer_chart208 C e z h]
    ring
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_mul]

end
end SlabHeat3D.EulerSum
