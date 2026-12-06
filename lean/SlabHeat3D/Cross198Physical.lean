import SlabHeat3D.Cross198Board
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

private theorem squeeze198 {ν : ℝ} {q d f : ℕ → ℝ}
    (a : Tendsto q atTop (𝓝 0)) (b : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ n in atTop,0≤f n ∧ f n≤budget198 ν (q n) (d n)) :
    Tendsto f atTop (𝓝 0) := by
  have c : Continuous (fun z : ℝ × ℝ => budget198 ν z.1 z.2) := by
    unfold budget198
    fun_prop
  have lim : Tendsto (fun n => budget198 ν (q n) (d n)) atTop (𝓝 (budget198 ν 0 0)) :=
    (c.tendsto (0,0)).comp (a.prodMk_nhds b)
  rw [show budget198 ν 0 0=0 by simp [budget198] ] at lim
  exact squeeze_zero' (h.mono fun _ e => e.1) (h.mono fun _ e => e.2) lim

include scale hd aspect hg in
/-- R22 (198) in the original Gibbs star norm. Keep the true orthogonal
observables, the total input, the triangular weights and the plus sign
of the position return. -/
theorem r22_198 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (η : ℝ) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let V := W n s
      let x := halfSlots (F n V β l η)
      let K := nextLayerX V (R₀ n) (w n η) x 1
      let Y := layerY V (R₀ n) (w n η) x 1
      let H := action197 V 0 false Y
      Real.sqrt (testPower ν 1 (ε n)
        (energyAppellTensor V (gibbs n (m n) ν 1 (ε n)) K-
          physicalGrade p zero_le_one (a n) V K-
          (6*(ε n:ℂ)) • physicalGrade p zero_le_one (a n) V H))
      else 0) atTop (𝓝 0) := by
  obtain ⟨b,_,_,bound⟩ := quadratic198 p a scale hd aspect g hg ha d hB β l
  have q := (coupling198 a scale).mul_const (b η)
  rw [zero_mul] at q
  have t := r22_198_coefficient p a scale hd aspect g hg ha d hB β l η
  refine squeeze198 (ν:=ν) q t ?_
  filter_upwards [board198 (m:=m) (B:=B) p a scale,bound,fourth_boards p a scale] with n h v board
  obtain ⟨s,_⟩ := board
  rw [dif_pos s,dif_pos s]
  refine ⟨Real.sqrt_nonneg _,(h s η (halfSlots (F n (W n s) β l η))).trans (budget_mono198 ?_ le_rfl)⟩
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (v s η) (a n)

end
end SlabHeat3D.EulerSum
