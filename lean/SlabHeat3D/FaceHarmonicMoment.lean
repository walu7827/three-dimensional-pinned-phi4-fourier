import SlabHeat3D.FaceAngularInversion
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε

private theorem momentum_parts (i : I) {f : Ph → ℝ} (hf : TG f) :
    (∫ x,x.2 i*f x ∂ρ)=∫ x,momentumD i f x ∂ρ := by
  simp_rw [energy_momentum_partial hν unitSpring he hs]
  rw [←show (∫ x,f x*energyChart W x (.inr i) ∂ρ)=
    ∫ x,energyPartial W⁻¹ (.inr i) f x ∂ρ from harmonic_parts hν unitSpring he hs _ hf]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

private theorem twice (i : I) {f g : Ph → ℝ} {d : ℝ}
    (a : WickStep (momentumDirection i) f g)
    (b : WickStep (momentumDirection i) g (fun _ => d)) :
    (∫ x,(x.2 i^2-1)*f x ∂ρ)=d := by
  letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
  have p : WickStep (momentumDirection i) (fun x => x.2 i) (fun _ => 1) :=
    (WickStep.linear _ (energyLeg W (.inr i))).replace
      (fun _ => by rw [energy_leg_momentum,if_pos rfl])
  have v := momentum_parts hν he hs i b.growth
  simp only [momentumD,b.value,integral_const,probReal_univ,one_smul] at v
  have u := momentum_parts hν he hs i (p.mul a).growth
  simp only [momentumD,(p.mul a).value,one_mul] at u
  have j : Integrable (fun x => x.2 i*(x.2 i*f x)) ρ := harmonic_integrable hν unitSpring he hs (p.growth.mul (p.growth.mul a.growth))
  have l := harmonic_integrable hν unitSpring he hs a.growth
  have k : Integrable (fun x => x.2 i*g x) ρ := harmonic_integrable hν unitSpring he hs (p.growth.mul b.growth)
  simp only [sub_mul,one_mul,sq,mul_assoc]
  rw [integral_sub j l,
    u,integral_add l k,v]
  ring

/-- The same two momentum derivatives read the harmonic and interacting
laws. No comparison of position densities is used. -/
theorem face_same_entry (i : I) (a b : J) :
    (∫ x,(x.2 i^2-1)*centeredEntry W a b x ∂ρ)=
      ∫ x,(x.2 i^2-1)*centeredEntry W a b x ∂G := by
  rw [source_momentum_entry hν he]
  let d := fun j : J => if j=.inr i then (1:ℝ) else 0
  have h (j : J) : WickStep (momentumDirection i) (fun x => energyChart W x j) (fun _ => d j) :=
    (WickStep.linear _ (energyLeg W j)).replace (fun _ => energy_leg_momentum _ _ _)
  have u : WickStep (momentumDirection i) (centeredEntry W a b)
      (fun x => d a*energyChart W x b+d b*energyChart W x a) :=
    (((h a).mul (h b)).sub (.constant _ _)).replace (fun x => by ring)
  exact twice hν he hs i u (((h b).scale (d a) |>.add ((h a).scale (d b))).replace
    (fun _ => by change d a*d b+d b*d a=2*d a*d b; ring))

end
end SlabHeat3D
