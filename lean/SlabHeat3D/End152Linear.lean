import SlabHeat3D.End152Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
open Matrix

theorem rawQ152_mix (T ξ : ℝ) (A D : Mat) (c d : ℂ) :
    rawQ152 p a s (c • A+d • D) T ξ=
      c • rawQ152 p a s A T ξ+d • rawQ152 p a s D T ξ := by
  unfold rawQ152 collect152
  rw [Finset.smul_sum,Finset.smul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ext b e
  let v := j.1
  let w := pairedTail j.1 j.2
  let y := pairedTail j.1 (pairedTail j.2 0)
  let z := pairedTail j.1 (pairedTail j.2 1)
  let f := fun X => kernel152 p a s X v w y z b e
  have i (X : Mat) (r : ℂ) : IntegrableOn (fun t => r*(portPhase ξ t*f X t)) (Icc 0 T) :=
    (continuous_const.mul ((phase_cont ξ).mul (kernel152_cont p a s X v w y z b e))).integrableOn_Icc
  change (∫ t in Icc 0 T,portPhase ξ t*f (c • A+d • D) t)=
    c*(∫ t in Icc 0 T,portPhase ξ t*f A t)+d*(∫ t in Icc 0 T,portPhase ξ t*f D t)
  rw [←integral_const_mul,←integral_const_mul,←integral_add (i A c) (i D d)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [f,v,w,y,z]
  rw [kernel152_mix p a s (labels152_once j)]
  ring

def initial152 (T ξ : ℝ) (A : J → J → ℂ) :=
  truePair ν 1 ε (testQ152 p a s (Matrix.of A) T ξ) 0/(Vol:ℂ)

theorem initial152_mix (hn : 0<n) (T ξ : ℝ) (A D : J → J → ℂ) (c d : ℂ) :
    initial152 p a s T ξ (c • A+d • D)=
      c*initial152 p a s T ξ A+d*initial152 p a s T ξ D := by
  let F := fun X (j : J × J) => rawQ152 p a s (Matrix.of X) T ξ j.1 j.2
  have e : F (c • A+d • D)=c • F A+d • F D := by
    funext j
    exact congrArg (fun X => X j.1 j.2) (rawQ152_mix p a s T ξ (Matrix.of A) (Matrix.of D) c d)
  let g := endpointMap152 (M:=M) p a s hn 0
  change g (F (c • A+d • D))/(Vol:ℂ)=c*(g (F A)/(Vol:ℂ))+d*(g (F D)/(Vol:ℂ))
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem initial152_integrable (hn : 0<n) {T : ℝ} (A : ℝ → J → J → ℂ)
    (late : ∀ b e,LatePhaseZero (fun _ => 1) n T (fun η => A η b e)) :
    Integrable (fun η => initial152 p a s T (η/n) (A η)) := by
  let X := fun η => Matrix.of (A η)
  let f := fun η (j : J × J) => rawQ152 p a s (X η) T (η/n) j.1 j.2
  have h := late_linear (f:=f) (fun j => rawQ152_late p a s X late j.1 j.2) (endpointMap152 p a s hn 0)
  have i := h.integrable
  simp only [one_mul] at i
  exact i.div_const _

end
end SlabHeat3D.EulerSum
