import SlabHeat3D.Variance44Internal
import SlabHeat3D.Variance44Collect
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

local notation "Ph" => Phase n M
local notation "Four" => ComplexSlots J 4
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

/-- In physical coordinates the centered reference Wick tensor is the
true Appell tensor plus the six internal contractions, also centered. -/
theorem variance44_shift (T : Four) (x y : Ph) :
    let Q := collected44 (delta44 U ν ε) T
    energyAppellTensor 1 H T x-energyAppellTensor 1 H T y=
      (energyAppellTensor 1 G T x-energyAppellTensor 1 G T y)+
      (energyAppellTensor 1 G Q x-energyAppellTensor 1 G Q y) := by
  let D := delta44 U ν ε
  let q := fun i j => pairRead44 G i j x y
  have e0 := collect44_sum D T q 0 1 2 3
    (fun a₁ b v w => ![a₁,b,v,w]) (fun u => by funext t; fin_cases t <;> rfl) (fun _ _ _ _ => rfl)
  have e1 := collect44_sum D T q 0 2 1 3
    (fun a₁ b v w => ![a₁,v,b,w]) (fun u => by funext t; fin_cases t <;> rfl) (fun _ _ _ _ => rfl)
  have e2 := collect44_sum D T q 0 3 1 2
    (fun a₁ b v w => ![a₁,v,w,b]) (fun u => by funext t; fin_cases t <;> rfl) (fun _ _ _ _ => rfl)
  have e3 := collect44_sum D T q 1 2 0 3
    (fun a₁ b v w => ![v,a₁,b,w]) (fun u => by funext t; fin_cases t <;> rfl) (fun _ _ _ _ => rfl)
  have e4 := collect44_sum D T q 1 3 0 2
    (fun a₁ b v w => ![v,a₁,w,b]) (fun u => by funext t; fin_cases t <;> rfl) (fun _ _ _ _ => rfl)
  have e5 := collect44_sum D T q 2 3 0 1
    (fun a₁ b v w => ![v,w,a₁,b]) (fun u => by funext t; fin_cases t <;> rfl) (fun _ _ _ _ => rfl)
  have t := sum_congr (show (Finset.univ : Finset (Fin 4 → J))=Finset.univ from rfl)
    (fun u _ => congrArg (· * T u) (variance44_internal p a s u x y))
  simp only [add_mul,sum_add_distrib] at t
  change (∑ u,((rawAppell H u x:ℂ)-rawAppell H u y)*T u)=
    (∑ u,((rawAppell G u x:ℂ)-rawAppell G u y)*T u)+
    (∑ u,D (u 0) (u 1)*q (u 2) (u 3)*T u)+
    (∑ u,D (u 0) (u 2)*q (u 1) (u 3)*T u)+
    (∑ u,D (u 0) (u 3)*q (u 1) (u 2)*T u)+
    (∑ u,D (u 1) (u 2)*q (u 0) (u 3)*T u)+
    (∑ u,D (u 1) (u 3)*q (u 0) (u 2)*T u)+
    (∑ u,D (u 2) (u 3)*q (u 0) (u 1)*T u) at t
  rw [e0,e1,e2,e3,e4,e5] at t
  have h (u : Fin 2 → J) : ![u 0,u 1]=u := by funext i; fin_cases i <;> rfl
  have qh (u : Fin 2 → J) : q (u 0) (u 1)=(rawAppell G u x:ℂ)-rawAppell G u y := by
    unfold q pairRead44
    rw [h,Complex.ofReal_sub]
  simp only [qh] at t
  intro Q
  simp only [energyAppellTensor,←sum_sub_distrib,←sub_mul]
  simp only [Q,collected44,Pi.add_apply,
    pairArray44,mul_add,sum_add_distrib]
  simp only [add_assoc] at t ⊢
  exact t

theorem variance44_identity (T : Four) :
    let f := energyAppellTensor 1 H T
    (fun x => f x-(∫ y,f y ∂G))=
      energyAppellTensor 1 G T+energyAppellTensor 1 G (collected44 (delta44 U ν ε) T) := by
  intro f
  let Q := collected44 (delta44 U ν ε) T
  let g := energyAppellTensor 1 G T
  let h := energyAppellTensor 1 G Q
  let c := f 0-(g 0+h 0)
  have e (x) : f x=g x+h x+c := by
    have w : f x-f 0=(g x-g 0)+(h x-h 0) := variance44_shift p a s T x 0
    unfold c
    linear_combination w
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  obtain ⟨ig,zg⟩ := variance44_center p a s (by decide : 0<4) T
  obtain ⟨ih,zh⟩ := variance44_center p a s (by decide : 0<2) Q
  have v : (∫ y,f y ∂G)=c := by
    simp_rw [e]
    have i : Integrable (fun x => g x+h x) G := ig.add ih
    rw [integral_add i (integrable_const c)]
    change (∫ x,energyAppellTensor 1 G T x+energyAppellTensor 1 G Q x ∂G)+_=c
    rw [integral_add ig ih,zg,zh]
    simp
  funext x
  rw [v,e,add_sub_cancel_right]
  rfl

end
end SlabHeat3D.EulerSum
