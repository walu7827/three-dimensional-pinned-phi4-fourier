import SlabHeat3D.EndpointLeg
import SlabHeat3D.BranchHS
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- R13 (113) at time a before Fourier integration. Position is X=x/ℓ,
so travel during kinetic time ℓa is normalTravel times a in this coordinate. -/
def endpointSignal (ν : ℝ) (F : PacketPoint → ℂ) (X k : ℝ) (y z : WaveCircle)
    (s : Bool) (a : ℝ) :=
  let d := limitingNormalMass ν y z
  let j := endpointLeg d X s k a
  ((wallReflectivity d k ^ j : ℝ):ℂ)*branchAmplitude F (rayEndpoint d X a s k j y z) s

theorem endpoint_signal_measurable {F : PacketPoint → ℂ} (c : Continuous F)
    (ν X k : ℝ) (y z : WaveCircle) (s : Bool) :
    Measurable (endpointSignal ν F X k y z s) := by
  let d := limitingNormalMass ν y z
  let f := fun q : ℕ × ℝ =>
    ((wallReflectivity d k ^ q.1 : ℝ):ℂ)*branchAmplitude F (rayEndpoint d X q.2 s k q.1 y z) s
  have v : Continuous (fun x => branchAmplitude F x s) := by
    cases s <;> simp only [branchAmplitude,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have m : Measurable f := by
    apply measurable_from_prod_countable_right
    intro j
    have t : Continuous (fun a => rayEndpoint d X a s k j y z) := by
      unfold rayEndpoint rayPosition firstSpan rayGap
      split <;> fun_prop
    exact (continuous_const (y := ((wallReflectivity d k ^ j : ℝ):ℂ)) |>.mul (v.comp t)).measurable
  exact m.comp ((endpoint_leg_measurable d X s k).prodMk measurable_id)

theorem endpoint_signal_bound {F : PacketPoint → ℂ} (c : Continuous F) {ν : ℝ} (p : 0<ν)
    {X k : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hk : Real.sin k≠0) (y z : WaveCircle) (s : Bool) :
    ∃ C : ℝ,∀ a,0≤a → ‖endpointSignal ν F X k y z s a‖≤C := by
  obtain ⟨C,b⟩ := packet_symbol_bounded c
  refine ⟨C,?_⟩
  intro a ha
  let d := limitingNormalMass ν y z
  let j := endpointLeg d X s k a
  have h := limit_mass_positive p y z
  have e := endpoint_gap h hk hx s ha
  have u : (rayEndpoint d X a s k j y z).1 ∈ Set.Icc (0:ℝ) 1 := by
    change firstSpan _ (rayGap d X a s k j) ∈ _
    change rayGap d X a s k j ∈ Set.Ioc (0:ℝ) 1 at e
    unfold firstSpan
    split
    · exact ⟨sub_nonneg.mpr e.2,sub_le_self _ e.1.le⟩
    · exact ⟨e.1.le,e.2⟩
  have r := wall_reflectivity_nonneg d k
  unfold endpointSignal
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg r _)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r (wall_reflectivity_lt_one h hk).le)).trans
  unfold branchAmplitude
  split <;> exact b _ u

/-- Fourier time integral in (113), first on a real normal representative. -/
def endpointFourier (ν B η : ℝ) (F : PacketPoint → ℂ) (X k : ℝ) (y z : WaveCircle) (s : Bool) :=
  ∫ a in Set.Ioc (0:ℝ) B,portPhase η a*endpointSignal ν F X k y z s a

end
end SlabHeat3D
