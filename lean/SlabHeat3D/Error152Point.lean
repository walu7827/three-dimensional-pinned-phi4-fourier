import SlabHeat3D.End152Middle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

/-- Each ordered remainder still contains the unique Hessian label. -/
theorem orderedPart152_mix {v w y z : Fin 4} (h : once152 v w y z)
    (t : ℝ) (i : S) (b e : J) (A D : Mat) (c d : ℂ) :
    let f := fun X => error150 Δ (native44 U X t v) (native44 U X t w) i*
      (native44 U X t y i b*native44 U X t z i e)
    f (c • A+d • D)=c*f A+d*f D := by
  simp only [error150,cPair,returnMomentum,q149,Finset.sum_mul,Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  exact product152_mix h (native152_reads p a s t v i (.inr j)) (native152_reads p a s t w i (.inl k))
    (native152_reads p a s t y i b) (native152_reads p a s t z i e) _ c d A D

theorem orderedPoint152_mix {v w y z : Fin 4} (h : once152 v w y z)
    (ξ t : ℝ) (b e : J) (A D : Mat) (c d : ℂ) :
    let f := fun X => point152 U X y z (ordered152 U Δ X v w) ξ t b e
    f (c • A+d • D)=c*f A+d*f D := by
  have g : once152 w v y z := by unfold once152 at *; tauto
  simp only [point152,of_apply]
  rw [mul_left_comm c, mul_left_comm d,←mul_add]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have r := orderedPart152_mix p a s h t i b e A D c d
  have u := orderedPart152_mix p a s g t i b e A D c d
  dsimp only at r u
  simp only [ordered152,add_mul,r,u]
  ring

theorem error152_mix {v w y z : Fin 4} (h : once152 v w y z)
    (T ξ : ℝ) (A D : Mat) (c d : ℂ) :
    let f := fun X => error152 U K Δ ε X v w y z 0 T ξ
    f (c • A+d • D)=c • f A+d • f D := by
  ext b e
  let r := fun X t => point152 U X y z (ordered152 U Δ X v w) ξ t b e
  let u := fun X t => portPhase ξ t*kernel152 p a s X v w y z b e t
  have j (X : Mat) (k : ℂ) : IntegrableOn (fun t => k*r X t) (Icc 0 T) :=
    (continuous_const.mul (point152_cont U X y z _ (ordered152_cont U Δ X v w) ξ b e)).integrableOn_Icc
  have i : (∫ t in Icc 0 T,r (c • A+d • D) t)=
      c*(∫ t in Icc 0 T,r A t)+d*(∫ t in Icc 0 T,r D t) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add (j A c) (j D d)]
    exact integral_congr_ae (Eventually.of_forall fun t => orderedPoint152_mix p a s h ξ t b e A D c d)
  have k (t) : u (c • A+d • D) t=c*u A t+d*u D t := by
    unfold u
    rw [kernel152_mix p a s h]
    ring
  change u (c • A+d • D) 0-u (c • A+d • D) T+(∫ t in Icc 0 T,r (c • A+d • D) t)=
    c*(u A 0-u A T+(∫ t in Icc 0 T,r A t))+d*(u D 0-u D T+(∫ t in Icc 0 T,r D t))
  rw [i,k,k]
  ring

end
end SlabHeat3D.EulerSum
