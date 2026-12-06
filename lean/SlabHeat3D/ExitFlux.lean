import SlabHeat3D.ExitGeometry
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- R1 signed outgoing flux density. Integrating over the wave torus counts
each outgoing half-space once, with η_L=1 and η_R=-1. -/
def exitFactor (ν : ℝ) (w : SlabWave) : ℂ :=
  impactSign (exitSide w)*((exitSpeed ν w*(1-exitReflection ν w)/2:ℝ):ℂ)

def exitFlux (ν ℓ : ℝ) (f : PacketPoint → ℂ) (q : ℝ × SlabWave) : ℂ :=
  exitFactor ν q.2 * ((rayEnergy ν false (max (q.1/ℓ) 0) (exitPoint q.2):ℂ) *
    f (slabRay ν false (max (q.1/ℓ) 0) (exitPoint q.2)))

def exitLeg (ν ℓ : ℝ) (j : ℕ) : Set (ℝ × SlabWave) :=
  {q | rayCount ν false (q.1/ℓ) (exitPoint q.2)=j}

def cellHit (ν ℓ T : ℝ) (j : ℕ) (f : PacketPoint → ℂ) (x : PacketPoint) :=
  hitMass (limitingNormalMass ν x.2.2.1 x.2.2.2) (normalAngle x.2.1) true j *
    hitBy (exitClock ν ℓ j x) T * f x

theorem exit_flux_leg_change (p : 0<ν) (hl : 0<ℓ) (T : ℝ) (j : ℕ)
    (f : PacketPoint → ℂ) (w : SlabWave) (hk : Real.sin (normalAngle w.1)≠0) :
    ∀ᵐ X ∂volume,
      (Ioc 0 T).indicator (fun r => (exitLeg ν ℓ j).indicator (exitFlux ν ℓ f) (r,exitWave j w))
        (exitClock ν ℓ j (X,w))=
      exitSpeed ν w • (Ico 0 1).indicator (fun x => cellHit ν ℓ T j f (x,w)) X := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (1:ℝ)] with X x0 x1
  obtain ⟨s,v,b,d,c,g⟩ := exit_geometry p hl w hk j X x0 x1
  let r := exitClock ν ℓ j (X,w)
  by_cases ht : r ∈ Ioc 0 T
  · rw [indicator_of_mem ht]
    by_cases hx : X ∈ Ico (0:ℝ) 1
    · have a := (c ht.1).mpr hx
      obtain ⟨y,u⟩ := g a
      rw [indicator_of_mem hx,indicator_of_mem (show (r,exitWave j w) ∈ exitLeg ν ℓ j from a)]
      unfold r at ht ⊢
      simp only [exitFlux,max_eq_left (div_nonneg ht.1.le hl.le),y,u,exitFactor,s,v,b,
        cellHit,hitBy,if_pos ht.2,hitMass,Complex.real_smul]
      unfold exitSide exitReflection
      push_cast
      ring
    · have a : (r,exitWave j w) ∉ exitLeg ν ℓ j := fun h => hx ((c ht.1).mp h)
      rw [indicator_of_notMem a,indicator_of_notMem hx,smul_zero]
  · rw [indicator_of_notMem ht]
    by_cases hx : X ∈ Ico (0:ℝ) 1
    · have a : ¬exitClock ν ℓ j (X,w)≤T := fun h => ht ⟨d hx,h⟩
      simp [indicator_of_mem hx,cellHit,hitBy,a]
    · rw [indicator_of_notMem hx,smul_zero]

end
end SlabHeat3D
