import SlabHeat3D.BareTestGrowth
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

/-- A finite-board dominator for differentiating the endpoint pairing.
No size-uniform or large-time decay is used here. -/
theorem bare_orbit_bound (hν : 0<ν) :
    ∃ b : Ph → ℝ,TG b ∧ ∀ x t,‖bareState ν t x‖≤b x := by
  let D := (decodeEnergy U⁻¹).toContinuousLinearMap
  let E := fun x : Ph => ∑ j,(energyChart U x j)^2
  have g : TG E := Function.HasTemperateGrowth.sum fun j _ =>
    (energyLeg U j).hasTemperateGrowth.pow 2
  refine ⟨fun x => ‖D‖*(1+E x),(Function.HasTemperateGrowth.const _).mul
    ((Function.HasTemperateGrowth.const _).add g),?_⟩
  intro x t
  let y := bareState ν t x
  have e : E y=E x := by
    simpa only [E,y,bare_rotation_chart hν,dotProduct,sq] using
      bare_rotation_pair hν t (energyChart U x) (energyChart U x)
  have u : ‖energyChart U y‖≤1+E x := by
    rw [←e]
    have p : 0≤E y := sum_nonneg fun _ _ => sq_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by linarith : 0≤1+E y)).mpr fun j => ?_
    have a : (energyChart U y j)^2≤E y :=
      single_le_sum (f:=fun k => (energyChart U y k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have v := (D.le_opNorm (energyChart U y)).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _))
  change ‖decodeEnergy U⁻¹ (energyChart U y)‖≤_ at v
  rw [decode_energy_chart _ _ (bare_inverse_id hν).1] at v
  exact v

theorem bare_score_bound (hν : 0<ν) {f : Ph → ℂ} (h : TG f) :
    ∃ b : Ph → ℝ,Integrable b (bareLaw ν) ∧
      ∀ x t,‖bareScore ν (bareState ν t x)*f x‖≤b x := by
  obtain ⟨a,g,u⟩ := bare_orbit_bound (n:=n) (M:=M) hν
  obtain ⟨k,C,p,w⟩ := (bare_score_growth (n:=n) (M:=M) ν).norm_iteratedFDeriv_le_uniform 0
  let r := fun x => C*(1+a x)^k
  have v : TG r := (Function.HasTemperateGrowth.const _).mul
    (((Function.HasTemperateGrowth.const _).add g).pow _)
  refine ⟨fun x => ‖(r x:ℂ)*f x‖,(bare_integrable ν ((bare_complex_growth v).mul h)).norm,?_⟩
  intro x t
  dsimp only
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have d := w 0 le_rfl (bareState ν t x)
  rw [norm_iteratedFDeriv_zero] at d
  exact d.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (u x t) 1) k) p).trans (le_abs_self _))

end
end SlabHeat3D
