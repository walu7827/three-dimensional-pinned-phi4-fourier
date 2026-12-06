import SlabHeat3D.BarePositionDecay
import SlabHeat3D.BareContractionDecay
import SlabHeat3D.BareSpecialRows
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

/-- R9 (79). Both inputs may already be arbitrary L² wave slices.
The constant precedes the time, frozen position and both inputs. -/
theorem bare_pair_decay (hν : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0≤t → ∀ (X : ℝ) (h f : Fn)
      (u : MemLp (fun k => h (X,k)) 2 waveLaw) (v : MemLp (fun k => f (X,k)) 2 waveLaw),
      let b := C*(1+t)^(-(7:ℝ)/6)*‖u.toLp _‖*‖v.toLp _‖
      ‖bareInfiniteWork ν h f X t‖≤b ∧ ‖bareInfiniteEndpoint ν h f X t‖≤b := by
  obtain ⟨D,dp,d⟩ := bare_position_decay hν
  let K := 2/ν
  let J := 6*D*2*(2*(K*K))^2+18*D*D*(2*K)^2
  have kp : 0<K := by unfold K; positivity
  refine ⟨J*(2+4*K)*8,by unfold J; positivity,?_⟩
  intro t ht X h f u v
  have wp := dispersion_weight_pos ht
  have one : 1≤dispersionWeight t := by
    simpa [dispersionWeight] using dispersion_weight_mono (t:=0) le_rfl ht
  have a : BareL2 (fun k => h (X,k)) ‖u.toLp _‖ := ⟨u,le_rfl⟩
  have b : BareL2 (fun k => f (X,k)) ‖v.toLp _‖ := ⟨v,le_rfl⟩
  have g (H : Side) (c : BareRowL2 X H ((2+4*K)*‖u.toLp _‖)) :
      ‖bareInfinitePair ν f X t H‖≤J*(2+4*K)*8*(1+t)^(-(7:ℝ)/6)*‖u.toLp _‖*‖v.toLp _‖ := by
    have e := bare_contraction_decay kp.le (by positivity) (by positivity) dp.le one
      (bare_position_max hν X 0) (bare_position_max hν X t) c (bare_work_l2 hν b t) (d t ht X)
    rw [neg_div,Real.rpow_neg (by linarith : 0≤1+t)]
    change _ ≤ J*(2+4*K)*8*(dispersionWeight t)⁻¹*_*_
    apply (le_div_iff₀' wp).mpr (show dispersionWeight t*‖bareInfinitePair ν f X t H‖≤
      J*((2+4*K)*‖u.toLp _‖)*(8*‖v.toLp _‖) from e) |>.trans_eq
    rw [div_eq_mul_inv]
    ring
  refine ⟨g _ (fun j => bare_l2_mono (bare_initial_l2 a j) ?_),
    g _ (fun j => bare_l2_mono (bare_end_l2 hν a j) ?_)⟩
  · rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  · change 4*_*K≤_
    rw [add_mul,mul_right_comm (4:ℝ)]
    exact le_add_of_nonneg_left (by positivity)

end
end SlabHeat3D
