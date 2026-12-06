import SlabHeat3D.Near196Sum
import SlabHeat3D.Near196Latest
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)
local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

include scale hd aspect hg in
/-- R22 (196) on the total input of (199), at every fixed layer l=j+1
with l ≥ 2. Retain the factor three, the amplification, the real Gibbs
grade and a common integrable frequency bound. -/
theorem r22_196 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j) :
    let r := fun n η => if s : 3*ε n<ν^4 then
      response196 p (a n) s B η (K₀ n s β l η j) else 0
    (∀ η,Tendsto (fun n => r n η) atTop (𝓝 0)) ∧
      ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
        ∀ᶠ n in atTop,∀ η,‖r n η‖≤b η := by
  intro r
  let k := layerPred j
  have hb := d.le.trans hB
  constructor
  · intro η
    have h (e : LegPair (k+3)) (σ : Equiv.Perm (Fin (k+3))) (q : Path191 (j+1)) :
        Tendsto (fun n => if s : 3*ε n<ν^4 then
      (Real.sqrt n:ℂ)*term196 p (a n) s B η σ e
        (v191 (W n s) B (η/n) (x₀ n s β l η) (j+1) q) else 0) atTop (𝓝 0) := by
      by_cases w : latest196 σ e
      · exact latest_limit196 p a scale hd aspect g hg ha d hB β l j hj η q σ e w
      exact old196 p a scale hd aspect g hg ha d hB β l j hj η q σ e w
    have t := (tendsto_finset_sum univ fun e _ => tendsto_finset_sum univ fun σ _ =>
      tendsto_finset_sum univ fun q _ => h e σ q).const_mul
        (3*(((k+3).factorial:ℝ)⁻¹:ℝ) : ℂ)
    simp only [sum_const_zero,mul_zero] at t
    refine t.congr' ?_
    filter_upwards [board196 (m:=m) p a scale hb η (k+2)] with n u
    obtain ⟨s,f,w⟩ := u
    simp only [r,dif_pos s,slabV195]
    rw [←propagated191]
    exact (sum196 p (a n) s w (v191 (W n s) B (η/n) (x₀ n s β l η) (j+1))).symm
  obtain ⟨b,i,bp,u⟩ := frequency195 p a scale hd aspect g hg ha d hB β l j
  let C := 3*readCost196 B (k+3)*(2*((k+3:ℕ):ℝ)^2*(1+1/ν)^2)
  have cp : 0≤C := by unfold C readCost196; positivity
  have small : ∀ᶠ n in atTop,ε n*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10 := by
    apply ((coupling198 a scale).mul_const _).eventually_le_const
    rw [zero_mul]
    norm_num
  refine ⟨fun η => C*b η,i.const_mul C,fun η => mul_nonneg cp (bp η),?_⟩
  filter_upwards [u,small,eventually_gt_atTop 0] with n h sm hn
  obtain ⟨s,z⟩ := h
  intro η
  obtain ⟨f,w⟩ := linear196 (M:=m n) (k:=k+2) p (a n) s hn hb η sm
  simp only [r,dif_pos s]
  exact response_bound196 p (a n) s w hn (slabV195 (W n s) B (η/n) (x₀ n s β l η) j) (z η).2

end
end SlabHeat3D.EulerSum
