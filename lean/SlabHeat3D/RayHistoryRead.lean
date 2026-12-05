import SlabHeat3D.ImpactSymbolBound
import SlabHeat3D.ImpactOverlap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The signed mass of hit i+1 in R6 (45). -/
def hitMass (d k : ℝ) (s : Bool) (i : ℕ) :=
  impactSign (imageWall (firstWall s k) i)*
    (((1-wallReflectivity d k)*wallReflectivity d k^i/2:ℝ):ℂ)

def rayRead (d X ℓ k : ℝ) (s : Bool) (F : ℝ → ℂ) :=
  ∑' i,hitMass d k s i*F (ℓ*impactTime d X s k i)

theorem ray_phase (d X ℓ k l t : ℝ) (s : Bool) :
    rayRead d X ℓ k s (portPhase (l/t))=impactSymbol d X ℓ k l t s := by
  apply tsum_congr
  intro i
  unfold hitMass impactTerm impactFactor
  ring

theorem hit_mass_sum {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0) (s : Bool) :
    HasSum (fun i => ‖hitMass d k s i‖) (1/2) := by
  have h := wall_reflectivity_lt_one hd hk
  have g := (hasSum_geometric_of_lt_one (wall_reflectivity_nonneg d k) h).mul_left
    ((1-wallReflectivity d k)/2)
  rw [show (1-wallReflectivity d k)/2*(1-wallReflectivity d k)⁻¹=(1:ℝ)/2 by
    have := sub_pos.mpr h
    field_simp] at g
  have e (i : ℕ) : ‖hitMass d k s i‖=(1-wallReflectivity d k)/2*wallReflectivity d k^i := by
    simpa [impactTerm,impactFactor,hitMass,portPhase] using impact_term_norm hd hk 0 0 0 1 s i
  simp_rw [e]
  exact g

theorem hit_test_bound {F : ℝ → ℂ} (b : ∀ u,‖F u‖≤1) (d X ℓ k : ℝ) (s : Bool) (i : ℕ) :
    ‖hitMass d k s i*F (ℓ*impactTime d X s k i)‖≤‖hitMass d k s i‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (b _)

theorem ray_read_summable {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (X ℓ : ℝ) (s : Bool) {F : ℝ → ℂ} (b : ∀ u,‖F u‖≤1) :
    Summable (fun i => ‖hitMass d k s i*F (ℓ*impactTime d X s k i)‖) :=
  (hit_mass_sum hd hk s).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (hit_test_bound b d X ℓ k s)

theorem ray_read_bound {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (X ℓ : ℝ) (s : Bool) {F : ℝ → ℂ} (b : ∀ u,‖F u‖≤1) :
    ‖rayRead d X ℓ k s F‖≤1/2 := by
  have a := ray_read_summable hd hk X ℓ s b
  have c := hit_mass_sum hd hk s
  exact (norm_tsum_le_tsum_norm a).trans
    ((a.tsum_le_tsum (hit_test_bound b d X ℓ k s) c.summable).trans_eq c.tsum_eq)

theorem hit_duration_nonneg {d k X ℓ : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (hx : X ∈ Set.Icc (0:ℝ) 1) (hl : 0≤ℓ) (s : Bool) (i : ℕ) :
    0≤ℓ*impactTime d X s k i := by
  have a : 0≤firstSpan (firstWall s k) X := by
    unfold firstSpan
    split
    · exact sub_nonneg.mpr hx.2
    · exact hx.1
  exact mul_nonneg hl (div_nonneg (add_nonneg a (Nat.cast_nonneg _)) (normal_travel_pos hd hk).le)

end
end SlabHeat3D
