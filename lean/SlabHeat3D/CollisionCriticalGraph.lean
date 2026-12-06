import SlabHeat3D.CollisionStationaryMap
import SlabHeat3D.MorseLocalInverse
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {ν : ℝ} {k : FreeWaves}

structure CollisionCriticalGraph (E : CollisionFrame ν k) (g : MorseParameter → MorseVariable) : Prop where
  zero : g 0=0
  smooth : ContDiffAt ℝ ⊤ g 0
  stationary : ∀ᶠ z in 𝓝 0,collisionPartial E (z,g z)=0
  unique : ∀ᶠ x in 𝓝 0,collisionPartial E x=0 → x.2=g x.1

/-- Solve the three selected stationarity equations with the six other
coordinates fixed. The full phase is only assumed critical at the center. -/
theorem collision_critical_graph (p : 0<ν) (E : CollisionFrame ν k)
    (h : fderiv ℝ (collisionChart ν k) 0=0) :
    ∃ g,CollisionCriticalGraph E g := by
  have z : collisionStationaryMap E 0=0 := by
    refine Prod.ext rfl ?_
    funext i
    simp [collisionStationaryMap,collisionPartial,h]
  obtain ⟨G,a⟩ := morse_local_inverse z (collision_stationary_smooth p E).contDiffAt
    (collision_stationary_injective p E)
  let g := fun z : MorseParameter => (G (z,0)).2
  have c : ContDiffAt ℝ ⊤ (fun z : MorseParameter => (z,(0:MorseVariable))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨g,congrArg Prod.snd a.inverse_zero,(a.inverse_smooth.comp
    (f:=fun z => (z,0)) 0 c).snd,?_,?_⟩
  · filter_upwards [c.continuousAt.tendsto.eventually a.right] with w hw
    have e : (G (w,0)).1=w := congrArg Prod.fst hw
    have t : G (w,0)=(w,g w) := Prod.ext e rfl
    change collisionStationaryMap E (G (w,0))=(w,0) at hw
    rw [t] at hw
    exact congrArg Prod.snd hw
  · filter_upwards [a.left] with x hx
    intro b
    rw [collisionStationaryMap,b] at hx
    exact congrArg Prod.snd hx.symm

def centeredOffset (E : CollisionFrame ν k) (g : MorseParameter → MorseVariable) (x : MorsePoint) :=
  E.coord (x.1,g x.1+x.2)

def graphOffset (E : CollisionFrame ν k) (g : MorseParameter → MorseVariable) (z : MorseParameter) :=
  E.coord (z,g z)

theorem graph_direction_sum (E : CollisionFrame ν k) (y : MorseVariable) :
    E.coord (0,y)=∑ i,y i • E.coord (0,morseAxis i) := by
  rw [←show ∑ i,y i • ((0,morseAxis i):MorsePoint)=(0,y) by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using morse_axis_sum y]
  simp only [map_sum,map_smul]

theorem graph_stationary {E : CollisionFrame ν k} {g : MorseParameter → MorseVariable}
    (h : CollisionCriticalGraph E g) :
    ∀ᶠ z in 𝓝 0,∀ y,fderiv ℝ (collisionChart ν k) (graphOffset E g z) (E.coord (0,y))=0 := by
  filter_upwards [h.stationary] with z hz
  intro y
  rw [graph_direction_sum,map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_smul,show fderiv ℝ (collisionChart ν k) (graphOffset E g z)
    (E.coord (0,morseAxis i))=0 from congrFun hz i,smul_zero]

end
end SlabHeat3D
