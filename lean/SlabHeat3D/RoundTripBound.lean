import SlabHeat3D.ReturnPhase
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

/-- R6 (49), before identifying the scalar by the energy pairing.
Contraction passes the outward error through the exact return flow. -/
theorem round_trip_bound (P : FlightData n) (p : Face M) (hn : 0<n)
    (hk : Real.sin P.k≠0) (j : ℕ) {t : ℝ} (ht : 0≤t) :
    let Q := returnFlight P j t
    let v := flightInput P p
    let w := slabEvolution A t v
    let c := legAmplitude P j t
    cLength (slabAdjoint A t w-(c*legAmplitude Q j t) • v)≤
      cLength (w-reflectedEnergy P p j t)+
      ‖c‖*cLength (slabEvolution A t (flightInput Q p)-reflectedEnergy Q p j t) := by
  intro Q v w c
  have sym : (A).IsSymm := by
    have h := (physical_energy_root_posDef (n:=n) (M:=M) hν unitSpring he hs).isHermitian
    exact h.eq
  have first := slab_evolution_contract hν he hs ht
    (turnEnergy w-turnEnergy (reflectedEnergy P p j t))
  rw [←turn_sub,turn_length,turn_sub,slab_evolution_sub,turn_reflected_packet,
    slab_evolution_smul] at first
  have z := coeff_add
    (slabEvolution A t (turnEnergy w)-c • slabEvolution A t (flightInput Q p))
    (c • (slabEvolution A t (flightInput Q p)-reflectedEnergy Q p j t))
  rw [coeff_smul,smul_sub,sub_add_sub_cancel] at z
  have e := z.trans (add_le_add first le_rfl)
  rw [slab_adjoint_turn A sym,←smul_smul,
    show legAmplitude Q j t • v=turnEnergy (reflectedEnergy Q p j t) by
      rw [turn_reflected_packet,show returnFlight Q j t=P from return_flight_twice P hn hk j t],
    ←turn_smul,←turn_sub,turn_length]
  exact e

end
end SlabHeat3D
