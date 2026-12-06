import SlabHeat3D.FlightForcing
import SlabHeat3D.UnpairedWalls
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

theorem integrated_forcing_bound {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
    (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u)) (J : ℕ) (B : ℝ) :
    let P := slabFlight (n:=n) hν he hs p s k b g
    let K := physicalHartree n M hν unitSpring he hs
    let V := openLayerContrast hν he hs n M
    (∫ t in Set.Icc 0 B,cLength (flightDefect P p K J t))≤
      (∑ j ∈ Finset.range (J+1),∫ t in Set.Icc 0 B,cLength (flightLayerSource P p V j t))+
      ((∫ t in Set.Icc 0 B,‖unpairedGhost P J t false‖)+
       (∫ t in Set.Icc 0 B,‖unpairedGhost P J t true‖)) := by
  intro P K V
  have d := slab_flight_pos (n:=n) hν he hs p s k b g
  have a (j : ℕ) := (flight_layer_cont d hg p V j).integrableOn_Icc (μ:=volume) (a:=0) (b:=B)
  have u (v : Bool) := (unpaired_cont d hg J v).norm.integrableOn_Icc (μ:=volume) (a:=0) (b:=B)
  have w := integrable_finset_sum (Finset.range (J+1)) (fun j _ => a j)
  have wu : Integrable (fun t => ‖unpairedGhost P J t false‖+‖unpairedGhost P J t true‖)
      (volume.restrict (Set.Icc 0 B)) := (u false).add (u true)
  rw [←integral_finset_sum _ (fun j _ => a j),←integral_add (u false) (u true),
    ←integral_add w wu]
  exact integral_mono (physical_forcing_cont hν he hs p s k b g hg J).integrableOn_Icc
    (w.add wu) (physical_forcing_bound hν he hs p s k b g hg J)

/-- R6 after (48), the full source needed for Duhamel. Time is microscopic.
The upper endpoint T is strictly before the next impact of the limiting ray.
No bound on the forcing or on the initial approximation is assumed. -/
theorem physical_forcing_limit {ν ℓ X T : ℝ} (hν : 0<ν) (hT : 0≤T)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (hs : ∀ n,3*ε n<ν^4) (h : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0) (J : ℕ)
    (stop : normalTravel (limitingNormalMass ν y z) k*T<firstSpan (firstWall s k) X+J) :
    Tendsto (fun n : ℕ =>
      let P := slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g
      let K := physicalHartree n (m n) hν unitSpring (he n) (hs n)
      ∫ t in Set.Icc 0 (T*n),cLength (flightDefect P (p n) K J t)) atTop (𝓝 0) := by
  let P := fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g
  have d := flight_mass_limit hν he hs (flight_coupling_limits he h).1 hy hz
  have a : 0<limitingNormalMass ν y z := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' d fun n => (physical_background_interval (n:=n) hν (he n) le_rfl (hs n) (p n)).1)
  have w := unpaired_wall_bound a d hx hb hT g hg s k J stop
  have u := unpaired_wall_limit (P:=P) hT J w
  have e := tendsto_finset_sum (Finset.range (J+1))
    (fun j _ => physical_layer_vanishes hν hT g hg s hk he hs h p b j)
  have r := e.add ((u false).add (u true))
  simp only [Finset.sum_const_zero,zero_add] at r
  exact squeeze_zero (fun _ => integral_nonneg fun _ => Real.sqrt_nonneg _)
    (fun n => integrated_forcing_bound hν (he n) (hs n) (p n) s k (b n) g hg J (T*n)) r

end
end SlabHeat3D
