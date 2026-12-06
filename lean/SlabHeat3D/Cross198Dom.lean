import SlabHeat3D.Cross198Physical
import SlabHeat3D.Cross198Frequency
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)

local notation "P" => fun k : ℕ => Real.exp (chartExponent ν 1 (variationExponent ν 1)*((k:ℝ)+1)^2)
local notation "A₆" => (P 6+2*P 5*P 6)*Real.sqrt (Nat.factorial 6:ℝ)
local notation "B₆" => 2*P 6*Real.sqrt (Nat.factorial 6:ℝ)
local notation "A₄" => Real.sqrt (Nat.factorial 4:ℝ)
local notation "B₄" => Real.exp (gradeExponent ν 1*(((4:ℕ):ℝ)+1)^2)

include scale hd aspect hg in
/-- The domination used when (198) enters the frequency integral in
(200). One integrable majorant works for every frequency on all
sufficiently large boards, with the test list still fixed. -/
theorem r22_198_dom (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    ∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η : ℝ,
      let V := W n s
      let x := halfSlots (F n V β l η)
      let K := nextLayerX V (R₀ n) (w n η) x 1
      let Y := layerY V (R₀ n) (w n η) x 1
      let H := action197 V 0 false Y
      Real.sqrt (testPower ν 1 (ε n)
        (energyAppellTensor V (gibbs n (m n) ν 1 (ε n)) K-
          physicalGrade p zero_le_one (a n) V K-
          (6*(ε n:ℂ)) • physicalGrade p zero_le_one (a n) V H))≤b η := by
  obtain ⟨q,iq,qp,qb⟩ := quadratic198 p a scale hd aspect g hg ha d hB β l
  obtain ⟨b,i,h⟩ := r22_191_size p a scale hd aspect g hg ha d hB β l 1
  obtain ⟨L,_,bound⟩ := board190_scale a scale
  let c := 126*(readingScale ν*(1+1/ν)^3)
  let e := fun η => c*L*((Fintype.card (Path191 2):ℝ)*‖b η‖)
  have ie : Integrable e := (i.norm.const_mul _).const_mul _
  refine ⟨fun η => budget198 ν (q η) (e η),?_,?_⟩
  · have r := (iq.const_mul A₆).add (ie.const_mul A₄)
    exact ((r.const_mul 2).add (((iq.const_mul B₆).add r).const_mul B₄)).const_mul 2
  filter_upwards [board198 (m:=m) (B:=B) p a scale,qb,h,bound,eventually_gt_atTop 0,
    (coupling198 a scale).eventually_le_const zero_lt_one] with n est v t z hn one
  intro s η
  let V := W n s
  let x := halfSlots (F n V β l η)
  refine (est s η x).trans (budget_mono198 ?_ ?_)
  · rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (v s η) (a n)).trans
      (mul_le_of_le_one_left (qp η) one)
  have u (i) : layerSize (u191 V B (η/n) x 1 i)≤‖b η‖ :=
    (le_add_of_nonneg_right (layer_size_nonneg _)).trans
      ((t s η i).trans (le_abs_self _))
  have cp := reading_scale_pos ν
  exact (frequency_cost198 p (a n) s hn B (η/n) x u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity)) (by positivity))

end
end SlabHeat3D.EulerSum
