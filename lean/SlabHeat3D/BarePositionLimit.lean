import SlabHeat3D.BarePositionEnergy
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

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

theorem bare_position_rate (C r : ℝ) :
    Tendsto (fun L : ℝ => C*(1+L)^(-(1:ℝ)/6)*r) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  simpa only [Function.comp_def,id_eq,neg_div,mul_zero,zero_mul] using
    (h.const_mul C).mul_const r

/-- The integer windows only select a jointly measurable representative.
The error estimate is for every real window, with the original constant. -/
theorem bare_position_limit (p : 0<ν) {C : ℝ} (cp : 0<C) {f : Fn}
    (u : MemLp f 2 μ) (d : ∀ L,MemLp (D ν L f) 2 μ)
    (a : ∀ L,0≤L → BareStrongRead ν p C L f) :
    ∃ y : H,Tendsto (fun n : ℕ => (d n).toLp _) atTop (𝓝 y) ∧
      ∀ L : ℝ,0≤L → ‖(d L).toLp _-y‖≤C*(1+L)^(-(1:ℝ)/6)*‖u.toLp _‖ := by
  let r := fun t : ℝ => C*(1+t)^(-(1:ℝ)/6)*‖u.toLp _‖
  have lim : Tendsto (fun n : ℕ => r n) atTop (𝓝 0) :=
    (bare_position_rate _ _).comp tendsto_natCast_atTop_atTop
  have b (t s : ℝ) (ht : 0≤t) (hs : 0≤s) :
      ‖(d t).toLp _-(d s).toLp _‖≤r t+r s := by
    unfold r
    rw [←add_mul]
    exact bare_position_difference p cp ht hs u _ _ (a t ht) (a s hs)
  have c : CauchySeq (fun n : ℕ => (d n).toLp _) := by
    rw [Metric.cauchySeq_iff]
    intro ε hp
    obtain ⟨N,h⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (half_pos hp)))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (b i j (by positivity) (by positivity)).trans_lt
      ((add_lt_add (h i hi) (h j hj)).trans_eq (add_halves ε))
  obtain ⟨y,t⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨y,t,fun L hl => ?_⟩
  have e := le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub t).norm
    (lim.const_add (r L)) (fun n => b L n hl (by positivity))
  rwa [add_zero] at e

end
end SlabHeat3D
