import SlabHeat3D.LocalFourLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "S" => PacketPoint → Matrix Bool Bool ℂ
variable {c f : ℕ → S} {C F : S} {K : ℝ}

private theorem slice_contraction {X : ℝ}
    (p : ∀ i j,SliceControl X K (fun n => localBracket (c n) (f n) i j)
      (localBracket C F i j)) :
    Tendsto (fun n => localContraction (c n) (f n) X) atTop (𝓝 (localContraction C F X)) ∧
    ∀ n,‖localContraction (c n) (f n) X‖≤6*(K*K*K*K)+18*(K*K*K*K) := by
  have q := p false false
  obtain ⟨a,b⟩ := local_four_limit q q q (p true true)
  obtain ⟨u,v⟩ := local_four_limit q q (p false true) (p true false)
  refine ⟨(a.const_mul 6).add (u.const_mul 18),fun n => (norm_add_le _ _).trans ?_⟩
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left (b n) (by norm_num))
    (mul_le_mul_of_nonneg_left (v n) (by norm_num))

theorem contraction_dominated
    (m : ∀ n,Continuous (localContraction (c n) (f n)))
    (a : ∀ᵐ X ∂cellLaw,∀ i j,SliceControl X K (fun n => localBracket (c n) (f n) i j)
      (localBracket C F i j)) :
    Integrable (localContraction C F) cellLaw ∧
    Tendsto (fun n => ∫ X in (0:ℝ)..1,localContraction (c n) (f n) X) atTop
      (𝓝 (∫ X in (0:ℝ)..1,localContraction C F X)) := by
  have h := a.mono fun _ p => slice_contraction p
  have t := h.mono fun _ e => e.1
  have b n := (m n).aestronglyMeasurable (μ:=cellLaw)
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop b t)
    (6*(K*K*K*K)+18*(K*K*K*K)) (h.mono fun _ e => le_of_tendsto' e.1.norm e.2),?_⟩
  have e (g : ℝ → ℂ) : (∫ X in (0:ℝ)..1,g X)=∫ X,g X ∂cellLaw := by
    rw [cellLaw,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e]
  exact tendsto_integral_of_dominated_convergence (fun _ => 6*(K*K*K*K)+18*(K*K*K*K))
    b (integrable_const _) (fun n => h.mono fun _ r => r.2 n) t

theorem finite_local_cont (C D : SpatialPolynomial) (ν ℓ l q : ℝ) (j : ℕ) :
    Continuous (localContraction (spatialSymbol C) (finiteRecordSymbol D ν ℓ l q j)) := by
  let m := fun n : ℕ => n+1
  have hm : Tendsto m atTop atTop := tendsto_add_atTop_nat 1
  have h := bracket_rows (m:=m) (spatial_blocks C)
    (blocks_mul (blocks_mul (spatial_blocks D) (face_blocks ν ℓ l q j)) (spatial_blocks D))
  have a := h false false
  exact ((four_rows_limit hm a a a (h true true)).1.const_mul 6).add
    ((four_rows_limit hm a a (h false true) (h true false)).1.const_mul 18)

end
end SlabHeat3D
