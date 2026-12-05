import SlabHeat3D.FrameGrid
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

local notation "μ" => cellLaw.prod (cellLaw.prod cellLaw)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem address_integral (i : N × Face M) {f : WaveCircle → E}
    (hf : Integrable f waveHaar) :
    (∫ q,{q | frameAddress n M q=i}.indicator (fun q => f q.1) q ∂frameLaw)=
      (1/slabVolume n M) • (∫ k,f k ∂waveHaar) := by
  let B := {x : ℝ × ℝ × ℝ | frameAddress n M (0,x)=i}
  have e : {q | frameAddress n M q=i}=(Set.univ : Set WaveCircle) ×ˢ B := by
    ext q
    exact (and_iff_right (Set.mem_univ q.1)).symm
  have m : MeasurableSet {q | frameAddress n M q=i} :=
    frame_address_measurable (measurableSet_singleton i)
  have v := frame_address_volume i
  rw [e,Measure.real_def,frameLaw,Measure.prod_prod,measure_univ,one_mul] at v
  rw [integral_indicator m,e,frameLaw,setIntegral_prod _ (hf.comp_fst μ).integrableOn,
    setIntegral_univ]
  simp_rw [setIntegral_const,Measure.real_def,v]
  rw [integral_smul]

/-- Replace the normalized sum of centres and transverse grid frequencies
by a single probability integral, retaining the continuous normal carrier. -/
theorem frame_cell_integral (f : N × Face M → WaveCircle → E)
    (hf : ∀ i,Integrable (f i) waveHaar) :
    Integrable (fun q => f (frameAddress n M q) q.1) frameLaw ∧
    (∫ q,f (frameAddress n M q) q.1 ∂frameLaw)=
      (1/slabVolume n M) • (∑ i,∫ k,f i k ∂waveHaar) := by
  let F := fun i => {q | frameAddress n M q=i}.indicator (fun q => f i q.1)
  have t (i : N × Face M) : Integrable (F i) frameLaw :=
    ((hf i).comp_fst μ).indicator (frame_address_measurable (measurableSet_singleton i))
  have e : (fun q => f (frameAddress n M q) q.1)=(fun q => ∑ i,F i q) := by
    funext q
    rw [sum_eq_single (frameAddress n M q)]
    · simp [F]
    · intro i _ hi
      exact Set.indicator_of_notMem (show q ∉ {q | frameAddress n M q=i} from Ne.symm hi) _
    · simp
  rw [e]
  refine ⟨integrable_finset_sum _ (fun i _ => t i),?_⟩
  rw [integral_finset_sum _ (fun i _ => t i),smul_sum]
  exact sum_congr rfl (fun i _ => address_integral i (hf i))

end
end SlabHeat3D
