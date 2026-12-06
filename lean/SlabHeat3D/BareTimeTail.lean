import SlabHeat3D.BarePairDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

private theorem power_tail (p : 0≤L) :
    IntegrableOn (fun t : ℝ => (1+t)^(-(7:ℝ)/6)) (Ioi L) ∧
    (∫ t in Ioi L,(1+t)^(-(7:ℝ)/6))=6*(1+L)^(-(1:ℝ)/6) := by
  have r : -(7:ℝ)/6 < -1 := by norm_num
  have q : 0<1+L := by linarith
  have e : (fun t : ℝ => 1+t) ⁻¹' Ioi (1+L)=Ioi L := by ext; simp
  have m := measurePreserving_add_left volume (1:ℝ)
  have a := (Homeomorph.addLeft (1:ℝ)).measurableEmbedding
  have i := (m.integrableOn_comp_preimage a).mpr (integrableOn_Ioi_rpow_of_lt r q)
  have u := m.setIntegral_preimage_emb a (fun t => t^(-(7:ℝ)/6)) (Ioi (1+L))
  rw [e] at i u
  refine ⟨i,u.trans ?_⟩
  rw [integral_Ioi_rpow_of_lt r q,show -(7:ℝ)/6+1= -1/6 by norm_num]
  ring

/-- Integrate the first bound of (79) only after the infinite-volume
limit. The finite windows supply measurability on the whole half-line. -/
theorem bare_time_tail {W : ℝ → ℂ} {K : ℝ} (p : 0≤L)
    (i : ∀ n : ℕ,IntegrableOn W (Ioc 0 n))
    (b : ∀ t : ℝ,0≤t → ‖W t‖≤K*(1+t)^(-(7:ℝ)/6)) :
    IntegrableOn W (Ioi 0) ∧
    ‖(∫ t in Ioi (0:ℝ),W t)-(∫ t in Ioc 0 L,W t)‖≤K*(6*(1+L)^(-(1:ℝ)/6)) := by
  have a : AEStronglyMeasurable W (volume.restrict (Ioi 0)) := by
    have e : Ioi (0:ℝ)=⋃ n : ℕ,Ioc (0:ℝ) n := by
      ext x
      simp only [Set.mem_Ioi,mem_iUnion,Set.mem_Ioc]
      exact ⟨fun h => ⟨_,h,(exists_nat_gt x).choose_spec.le⟩,fun ⟨_,h,_⟩ => h⟩
    rw [e]
    exact AEStronglyMeasurable.iUnion fun n => (i n).1
  have u : IntegrableOn W (Ioi 0) := by
    refine ((power_tail le_rfl).1.integrable.const_mul K).mono' a ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact b t ht.le
  have e : Ioc 0 L ∪ Ioi L=Ioi (0:ℝ) := by
    ext t
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact p.trans_lt h
    · exact fun h => (le_or_gt t L).imp (fun g => ⟨h,g⟩) id
  have d : Disjoint (Ioc 0 L) (Ioi L) :=
    Set.disjoint_left.mpr fun _ h g => (not_lt_of_ge h.2) g
  refine ⟨u,?_⟩
  rw [←e,setIntegral_union d measurableSet_Ioi (u.mono_set (fun _ h => h.1))
    (u.mono_set (Ioi_subset_Ioi p)),add_sub_cancel_left,←(power_tail p).2,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((power_tail p).1.integrable.const_mul K)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact b t (p.trans ht.le)

end
end SlabHeat3D
