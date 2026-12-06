import SlabHeat3D.BareLinkNorm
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

variable {A : ℝ} {f : Fn}

theorem bare_position_max (hν : 0<ν) (X t : ℝ) :
    BareRowMax X (barePositionSide ν t) (2/ν) := by
  intro j
  constructor
  · have c : Continuous (fun z => barePositionSide ν t z j) := by
      simp only [barePositionSide,barePositionSymbol,Matrix.mul_apply]
      exact continuous_finset_sum _ fun i _ => (line_symbol_cont hν t false i).mul (bare_symbol_cont ν i j)
    exact c.comp (continuous_const.prodMk continuous_id)
  intro k
  have b (y : WaveCircle) : (fourier 1 y).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have v := bare_frequency_pos hν (X,k)
  have q : ν≤bareFrequency ν (X,k) := by
    apply le_of_sq_le_sq _ v.le
    rw [bare_frequency_square hν,limitingNormalMass]
    linarith only [b k.1,b k.2.1,b k.2.2]
  simp only [barePositionSide,bare_position_polar hν,inverseScale,Bool.false_eq_true,if_false,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
  rw [div_eq_mul_inv,mul_comm (2:ℝ)]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hν q)
    (bare_rotation_unit ..) (norm_nonneg _) (by positivity)

theorem bare_flow_max (hν : 0<ν) (X t : ℝ) (i j : Bool) :
    Continuous (fun k : SlabWave => bareFlowSymbol ν t (X,k) i j) ∧
    ∀ k : SlabWave,‖bareFlowSymbol ν t (X,k) i j‖≤2 := by
  simp only [bare_flow_polar hν]
  refine ⟨?_,fun _ => bare_rotation_unit ..⟩
  have c := dispersion_cont ν
  unfold barePolarFlow polarSymbol lineRate
  apply continuous_finset_sum
  intro s _
  fun_prop

private theorem branch_l2 (a : BareL2 (fun k => f (X,k)) A) (i j : Bool) :
    BareL2 (fun k => branchMatrix f (X,k) i j) (2*A) := by
  have u (s : Bool) : BareL2 (fun k => branchAmplitude f (X,k) s) A := by
    cases s
    · exact bare_l2_reverse a
    · exact a
  have v (s : Bool) : BareL2 (fun k => branchAmplitude f (X,k) s*energyPolar s i*
      conj (energyPolar s j)) A := by
    have p : ‖energyPolar s i*conj (energyPolar s j)‖≤1 := by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_one₀ (bare_polar_bound s i) (norm_nonneg _) (bare_polar_bound s j)
    simp only [mul_assoc]
    simpa only [mul_one] using bare_l2_times (u s) continuous_const zero_le_one (fun _ => p)
  simp only [branchMatrix,polarSymbol,Fintype.sum_bool,two_mul A]
  exact bare_l2_add (v true) (v false)

theorem bare_initial_l2 (a : BareL2 (fun k => f (X,k)) A) :
    BareRowL2 X (bareInitialSide f) (2*A) := by
  intro j
  obtain ⟨u,h⟩ := branch_l2 a true j
  exact bare_l2_dom ⟨u,h⟩ u.aestronglyMeasurable.neg (fun _ => (norm_neg _).le)

theorem bare_work_l2 (hν : 0<ν) (a : BareL2 (fun k => f (X,k)) A) (t : ℝ) :
    BareRowL2 X (bareWorkSide ν f t) (8*A) := by
  intro j
  have u (i) := bare_l2_times (bare_initial_l2 a i) (bare_flow_max hν X t i j).1
    (by norm_num) (bare_flow_max hν X t i j).2
  rw [show 8*A=2*A*2+2*A*2 by ring]
  simp only [bareWorkSide,Matrix.mul_apply,Fintype.sum_bool]
  exact bare_l2_add (u true) (u false)

theorem bare_end_l2 (hν : 0<ν) (a : BareL2 (fun k => f (X,k)) A) :
    BareRowL2 X (bareEndSide ν f) (4*A*(2/ν)) := by
  intro j
  have u (i) := bare_l2_times (branch_l2 a i j) (bare_position_max hν X 0 i).1
    (by positivity) (bare_position_max hν X 0 i).2
  rw [show 4*A*(2/ν)=2*A*(2/ν)+2*A*(2/ν) by ring]
  simp only [bareEndSide,Matrix.mul_apply,Fintype.sum_bool,mul_comm (barePositionSymbol _ _ _ _ _)]
  exact bare_l2_add (u true) (u false)

end
end SlabHeat3D
