import SlabHeat3D.PolarDriftProjection
import SlabHeat3D.PolarSpatialChoice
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

theorem polar_board_error {e : ℝ} (h : 0≤e) (s : 3*e<ν^4) (D : SpatialPolynomial)
    {r : ℝ} (rp : 0≤r) (b : ∀ x i k,‖barePolarDrift ν x i k-slabSymbol D.terms x i k‖≤r)
    (Y R : Mat) {K : ℝ} (kp : 0≤K) (a : PairBound R K) :
    let C := complexStiffness (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one h s))
    hsDistance (packetOdd Y) (polarDriftAction C (of (packetOdd R)))≤
      hsDistance (polarDriftAction D.matrix R) Y+
      2*K*(Real.sqrt 2*(2*r)+polarDriftCost ν e n) := by
  intro C
  rw [polar_actual_project]
  refine (polar_distance_project Y (polarDriftAction C R)).trans ?_
  refine (hs_distance_triangle Y (polarDriftAction D.matrix R) _).trans ?_
  rw [short_distance_symm Y]
  refine add_le_add le_rfl ((polar_action_gap _ _ _ kp a).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine (hs_distance_triangle _ (polarPeriodic ν) _).trans ?_
  rw [short_distance_symm D.matrix]
  exact add_le_add (polar_spatial_distance p D rp b) (polar_drift_gap p h s)

/-- A single projected finite translation, bounded independently of
both sizes, serves for all sufficiently large boards. -/
theorem polar_board_approx (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (small : Tendsto ε atTop (𝓝 0))
    {R : Sym} (c : Continuous R) {Y : ∀ n,Matrix (E n) (E n) ℂ}
    (a : HasBlocks (m:=m) Y (polarSymbolAction (barePolarDrift ν) R))
    {δ : ℝ} (d : 0<δ) :
    ∃ j : ℕ,∃ K : ℝ,0≤K ∧
      (∀ n,PairBound (packetOdd (slabQuantize (n:=n) (M:=m n) (polarSolutionModes R j))) K) ∧
      ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
        let C := complexStiffness (energyDriftMatrix
          (hartreeEnergyRoot n (m n) p zero_le_one (he n) s))
        hsDistance (packetOdd (Y n)) (polarDriftAction C
          (of (packetOdd (slabQuantize (polarSolutionModes R j)))))<δ := by
  choose K kp u using fun j => slab_quantize_bound (polarSolutionModes R j)
  have w (j n) : PairBound (slabQuantize (n:=n) (M:=m n) (polarSolutionModes R j)) (K j) :=
    matrix_pair_of_action (A:=of (slabQuantize (polarSolutionModes R j))) (u j n (m n))
  obtain ⟨r,D,rp,t,b,v⟩ := polar_spatial_choice ν K kp
  have q := polar_symbol_limit c t b
  have e : 0<δ/3 := by positivity
  obtain ⟨j,h,k⟩ := ((q.eventually (gt_mem_nhds e)).and (v.eventually (gt_mem_nhds e))).exists
  refine ⟨j,K j,kp j,fun n => packet_odd_bound (w j n),?_⟩
  have z := (polar_drift_cost_limit small ν).const_mul (2*K j)
  rw [mul_zero] at z
  filter_upwards [polar_blocks_distance g hg hm (polar_action_blocks (D j) R j) a h,
    z.eventually (gt_mem_nhds e)] with n f l
  intro s
  refine (polar_board_error p (he n) s (D j) (rp j) (b j) (Y n) _ (kp j) (w j n)).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add f (add_lt_add k l)).trans_eq (by ring)

end
end SlabHeat3D
