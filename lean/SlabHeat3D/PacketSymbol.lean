import SlabHeat3D.PacketCellEnergy
import SlabHeat3D.PacketProjections
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle

/-- Position X and three angular frequencies. The continuous tests
are read on 0 ≤ X ≤ 1. -/
abbrev PacketPoint := ℝ × WaveCircle × WaveCircle × WaveCircle

def unitAngle (y : ℝ) : WaveCircle := ((2*π*y:ℝ) : WaveCircle)

@[fun_prop] theorem unit_angle_cont : Continuous unitAngle :=
  (AddCircle.continuous_mk' (2*π)).comp (continuous_const.mul continuous_id)

theorem unit_angle_reverse (y : ℝ) : unitAngle (1-y)= -unitAngle y := by
  unfold unitAngle
  rw [mul_sub,mul_one,sub_eq_add_neg,AddCircle.coe_add,AddCircle.coe_period,
    AddCircle.coe_neg,zero_add]

/-- The two R12 branches. The negative branch reverses all three
frequency coordinates. -/
def branchPoint (s : Bool) (k : WaveCircle) (x : ℝ × ℝ × ℝ) : PacketPoint :=
  if s then (x.1,k,unitAngle x.2.1,unitAngle x.2.2)
  else (x.1,-k,-unitAngle x.2.1,-unitAngle x.2.2)

def packetSample (g : PacketPoint → ℂ) (z : Ω) :=
  cubeSample z.1.1 ((ZMod.finEquiv M).symm z.1.2.1.1) ((ZMod.finEquiv M).symm z.1.2.1.2)
    (g ∘ branchPoint z.1.2.2 z.2)

theorem packet_sample_cont {g : PacketPoint → ℂ} (hg : Continuous g) :
    Continuous (packetSample (n:=n) (M:=M) g) := by
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨b,p,s⟩
  cases s <;> simp only [packetSample,cubeSample,Function.comp_def,branchPoint,
    Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem packet_sample_bound {g : PacketPoint → ℂ} {G : ℝ}
    (h : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖g x‖≤G) (z : Ω) :
    ‖packetSample g z‖≤G := by
  apply mesh_bound
  intro x hx
  apply mesh_bound
  intro y _
  apply mesh_bound
  intro r _
  exact h _ (by simpa [branchPoint,apply_ite Prod.fst] using hx)

def symbolEnergy (g : PacketPoint → ℂ) :=
  ∫ k,cubeEnergy (g ∘ branchPoint true k) ∂waveHaar

theorem unit_mean_reverse (f : ℝ → ℝ) : unitMean (fun x => f (1-x))=unitMean f := by
  unfold unitMean
  rw [intervalIntegral.integral_comp_sub_left f 1,sub_self,sub_zero]

theorem negative_branch_energy (g : PacketPoint → ℂ) (k : WaveCircle) :
    cubeEnergy (g ∘ branchPoint false k)=cubeEnergy (g ∘ branchPoint true (-k)) := by
  unfold cubeEnergy
  congr 1
  funext x
  rw [←unit_mean_reverse (fun y => unitMean fun z => ‖(g ∘ branchPoint true (-k)) (x,y,z)‖^2)]
  congr 1
  funext y
  rw [←unit_mean_reverse (fun z => ‖(g ∘ branchPoint true (-k)) (x,1-y,z)‖^2)]
  simp [branchPoint,unit_angle_reverse]

theorem packet_sample_square {g : PacketPoint → ℂ} (hg : Continuous g) (k : WaveCircle) :
    (∑ i : PacketIndex n M,‖packetSample g (i,k)‖^2)≤slabVolume n M*
      (cubeEnergy (g ∘ branchPoint true k)+cubeEnergy (g ∘ branchPoint true (-k))) := by
  let e := (ZMod.finEquiv M).toEquiv
  have h (s : Bool) :
      (∑ b : N,∑ p : Face M,‖packetSample g ((b,p,s),k)‖^2)≤
      slabVolume n M*cubeEnergy (g ∘ branchPoint s k) := by
    have c : Continuous (g ∘ branchPoint s k) := by
      cases s <;> simp only [Function.comp_def,branchPoint,Bool.false_eq_true,if_false,if_true] <;> fun_prop
    have t := cube_sample_energy (n+1) M c
    rw [slabVolume,area,←Nat.cast_one (R:=ℝ),←Nat.cast_add]
    refine le_trans (le_of_eq ?_) t
    apply sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type,←e.sum_comp]
    apply sum_congr rfl
    intro i _
    rw [←e.sum_comp]
    simp [packetSample,e]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  rw [mul_add,←negative_branch_energy]
  simpa only [Fintype.sum_prod_type] using add_le_add (h true) (h false)

end
end SlabHeat3D
