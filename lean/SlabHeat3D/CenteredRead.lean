import SlabHeat3D.ReferenceWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

/-- Two Gaussian contractions in the reference law. The first integration
by parts subtracts the same-side covariance, leaving the two cross slots. -/
theorem centered_read_parts (v w : J → ℝ) {f g : Ph → ℝ}
    (h : WickStep (D w) f g) :
    (∫ x,(chartRead U v x*chartRead U w x-v ⬝ᵥ w)*f x ∂ρ)=
      ∫ x,chartRead U v x*g x ∂ρ := by
  have a : WickStep (D w) (chartRead U v) (fun _ => v ⬝ᵥ w) :=
    (WickStep.linear _ _).replace fun _ => chart_read_direction hν he hs _ _
  have e := record_parts hν he hs w (a.mul h).growth
  simp_rw [(a.mul h).value] at e
  have i : Integrable (fun x => (v ⬝ᵥ w)*f x) ρ :=
    harmonic_integrable hν oneSpring he hs (a.next.mul h.growth)
  have j : Integrable (fun x => chartRead U v x*g x) ρ :=
    harmonic_integrable hν oneSpring he hs (a.growth.mul h.next)
  have k : Integrable (fun x => chartRead U v x*f x*chartRead U w x) ρ :=
    harmonic_integrable hν oneSpring he hs ((a.mul h).growth.mul (chartRead U w).hasTemperateGrowth)
  simp_rw [show ∀ x,(chartRead U v x*chartRead U w x-v ⬝ᵥ w)*f x=
    chartRead U v x*f x*chartRead U w x-(v ⬝ᵥ w)*f x from fun x => by ring]
  rw [integral_sub k i,e,integral_add i j,add_sub_cancel_left]

def centeredEntry (W : Root) (a b : J) (x : Ph) :=
  energyChart W x a*energyChart W x b-(if a=b then 1 else 0)

theorem entry_step (v : J → ℝ) (a b : J) :
    WickStep (D v) (centeredEntry U a b)
      (fun x => v a*energyChart U x b+v b*energyChart U x a) := by
  have e (j : J) : WickStep (D v) (fun x => energyChart U x j) (fun _ => v j) :=
    (WickStep.linear _ (energyLeg U j)).replace fun _ =>
      congrFun (chart_decode_energy _ _ (physical_energy_root_inverse hν oneSpring he hs).2.1 v) j
  exact (((e a).mul (e b)).sub (.constant _ _)).replace (fun x => by ring)

theorem centered_entry_pair (v w : J → ℝ) (a b : J) :
    (∫ x,(chartRead U v x*chartRead U w x-v ⬝ᵥ w)*centeredEntry U a b x ∂ρ)=
      w a*v b+w b*v a := by
  have e (j : J) : WickStep (D v) (fun x => energyChart U x j) (fun _ => v j) :=
    (WickStep.linear _ (energyLeg U j)).replace fun _ =>
      congrFun (chart_decode_energy _ _ (physical_energy_root_inverse hν oneSpring he hs).2.1 v) j
  letI := harmonic_probability (n:=n) (M:=M) hν oneSpring he hs
  have h := ((e b).scale (w a)).add ((e a).scale (w b))
  rw [centered_read_parts hν he hs v w (entry_step hν he hs w a b)]
  simp_rw [mul_comm (chartRead U v _)]
  rw [record_parts hν he hs v h.growth]
  simp_rw [h.value]
  simp

end
end SlabHeat3D
