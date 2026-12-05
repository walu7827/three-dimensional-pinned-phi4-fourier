import SlabHeat3D.PolarReadModes
import SlabHeat3D.PolarDriftGrid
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

/-- Use the same unit cell as R12. Only the values on this cell enter
the Fejér integral, even for a symbol without matching endpoint values. -/
def polarSolutionModes (R : Sym) (j : ℕ) :=
  fejerPolynomial (fun a b x => R (max 0 (min 1 x.1),x.2) a b) j

theorem polar_solution_characters (R : Sym) (j : ℕ) :
    PolarCharacters (polarSolutionModes R j) := by
  intro a
  exact fejer_mode_position _ _ _ _

theorem polar_solution_modes {R : Sym} (c : Continuous R) :
    RayMatrixLimit 0 (fun j _ x => slabSymbol (polarSolutionModes R j) x) (fun _ => R) := by
  intro i k
  let f := fun x : PacketPoint => R (max 0 (min 1 x.1),x.2) i k
  have a : Continuous f := (c.matrix_elem i k).comp (by fun_prop :
    Continuous (fun x : PacketPoint => (max 0 (min 1 x.1),x.2)))
  obtain ⟨K,h⟩ := packet_symbol_bounded (c.matrix_elem i k)
  have b (x) : ‖f x‖≤|K| :=
    (h _ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩).trans (le_abs_self K)
  have v := (a.comp (by unfold framePoint; fun_prop : Continuous framePoint)).aestronglyMeasurable
    (μ:=frameLaw)
  have e (j x) : slabSymbol (polarSolutionModes R j) x i k=frameMean f j x :=
    fejer_polynomial_value _ _ _ _ _ b v
  refine ⟨fun j => (slab_symbol_continuous _ i k).comp continuous_snd,
    ⟨|K|,abs_nonneg _,fun j _ _ x _ => (congrArg norm (e j x)).trans_le (frame_mean_bound b j x)⟩,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ray_cell_interior] with x hx
  intro _ _
  have eq : f x=R x i k := by
    simp [f,min_eq_right hx.2.le,max_eq_right hx.1.le]
  simp_rw [e,←eq]
  exact frame_mean_limit (abs_nonneg _) b v hx a.continuousAt

theorem polar_spatial_limit {D : ℕ → SpatialPolynomial} {r : ℕ → ℝ}
    (t : Tendsto r atTop (𝓝 0)) (b : ∀ j x i k,
      ‖barePolarDrift ν x i k-slabSymbol (D j).terms x i k‖≤r j) :
    RayMatrixLimit 0 (fun j _ x => slabSymbol (D j).terms x) (fun _ => barePolarDrift ν) := by
  intro i k
  obtain ⟨K,h⟩ := packet_symbol_bounded ((polar_drift_cont ν).matrix_elem i k)
  obtain ⟨G,w⟩ := t.bddAbove_range
  refine ⟨fun j => (slab_symbol_continuous _ i k).comp continuous_snd,
    ⟨|K|+|G|,by positivity,?_⟩,ae_of_all _ fun x _ _ => ?_⟩
  · intro j _ _ x hx
    have q := norm_add_le (barePolarDrift ν x i k) (slabSymbol (D j).terms x i k-barePolarDrift ν x i k)
    rw [add_sub_cancel,norm_sub_rev] at q
    exact q.trans (add_le_add ((h x hx).trans (le_abs_self _))
      ((b j x i k).trans ((w (mem_range_self j)).trans (le_abs_self _))))
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => by rw [dist_comm,dist_eq_norm]; exact b j x i k) t

end
end SlabHeat3D
