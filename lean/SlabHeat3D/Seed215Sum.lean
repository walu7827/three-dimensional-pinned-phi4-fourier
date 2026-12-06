import SlabHeat3D.Seed215History
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open PacketTopology Fin.CommRing
variable {n M : ℕ} [NeZero M] {ν ε B C : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "w₀" => fun ξ => paperWeights R₀ (fun _ => 1) ξ
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)

/-- Reassemble (193) on both actual last intervals of R24. -/
theorem history_marks215 (hn : 0<n) (hb : 0<B) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((2*B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (h : ℝ) (hp : 0≤h) (win : h≤B*n)
    (y : ComplexSlots J (layerPred j+3))
    (hy : y=(slabV195 U B ξ x j).val ∨ y=phaseV211 U B ξ x j) :
    reads215 U h y ((Fintype.card (Path191 (j+1)):ℝ)*
      (cost193 ν C B (j+1)*layerSize x*delay193 h)) := by
  have time : elapsed193 B n (j+1)+h≤(2*B+1)*n := by
    linarith [elapsed193_le hb n (j+1)]
  have avg (w : ℝ → ℂ) (hw : MemLp w 2 (volume.restrict (Icc 0 (R₀ j))))
      (unit : ∀ᵐ u ∂volume.restrict (Icc 0 (R₀ j)),‖w u‖≤1) :
      reads215 U h (symSlots (∑ t,z • layerIntegral U (R₀ j) w (u191 U B ξ x j t)))
        ((Fintype.card (Path191 (j+1)):ℝ)*(cost193 ν C B (j+1)*layerSize x*delay193 h)) :=
    reads215.sym hn (reads_sum215 hn _ (fun t => path_marks215 p a s hn hb hc decay ξ x j t hw unit h hp time))
  intro d e σ c
  rcases hy with rfl|rfl
  · change Real.sqrt n*size193 σ U h e c (z^(j+1) • layerY U R₀ (w₀ ξ) x (j+1))≤_
    rw [←propagated191 U B ξ x j]
    exact avg _ (paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) j)
      (window193 hb hn j ξ).2.2.2 e σ c
  have hw : MemLp (portPhase ξ) 2 (volume.restrict (Icc 0 (R₀ j))) := by
    simpa only [one_mul] using weighted_cont_mem (R:=R₀ j) (memLp_const (1:ℂ)) (phase_cont ξ)
  have q := avg _ hw (ae_of_all _ (fun t => (port_phase_unit ξ t).le)) e σ c
  rw [←Finset.smul_sum,sym_slots_smul,←layer_sum U hw,←layer_average U hw,
    (normalized191 U B ξ x j).2,layer_smul U hw,smul_smul,←pow_succ'] at q
  exact q

end
end SlabHeat3D.EulerSum
