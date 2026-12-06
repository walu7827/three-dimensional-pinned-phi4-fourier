import SlabHeat3D.Triple218Board
import SlabHeat3D.Triple218Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- R24 (218), second line up to the replacement of the all-new
integral. The remainder is o(ε) in the output factorial H¹ norm.
The time shift, damping and full propagation are still present. -/
theorem triple_physical218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K i : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      gradeH1218 B (fun r => down218 (W n s) (2*(l+i)+3) (Z (i+1) r)+
        (6*ε n) • newIntegral218 (W n s) (ε n) P Q K H w i r)≤δ*ε n := by
  intro K i δ dp
  let C := timeFactor218 B (2*(l+i)+4)*tripleCost218 ν (2*(l+i)+3)
  have cp : 0≤C := mul_nonneg (Real.sqrt_nonneg _) (tripleCost_nonneg218 ..)
  let d := δ/(C+1)
  have small : 0<d := by unfold d; positivity
  have pay : C*d≤δ := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) small.le).trans_eq ?_
    exact mul_div_cancel₀ δ (by positivity : C+1≠0)
  filter_upwards [old_time_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw
    K i d small,eventually_gt_atTop 0] with n q hn
  obtain ⟨s,h⟩ := q
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H Z
  have v := triple_board218 p (a n) s P Q K H hn hb.le cw sw i small.le (h η f hf x hx y hy)
  simp_rw [new_integral218 (W n s) (ε n) P Q K H w hn cw.continuous sw]
  refine v.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right pay (a n)))
  unfold C
  ring

end
end SlabHeat3D.EulerSum
