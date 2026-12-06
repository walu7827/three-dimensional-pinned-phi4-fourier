import SlabHeat3D.Pair218Board
import SlabHeat3D.Pair218Zero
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

open Classical
include scale hd aspect in
/-- R24 (218), positive layers. All terms containing an old leg are
negligible in the actual pairing. The displayed two-new-leg term still
requires (213) and the integrable time tail. -/
theorem third_old218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
      let Y := piece218 (W n s) (ε n) P Q K H w i
      ‖((n:ℝ)*ε n) • read218 p (a n) s B (same218 (W n s) (2*(l+i)+3) ∘ Z (i+1))+
        ((n:ℝ)*ε n^2) • read218 p (a n) s B (part218 (W n s) (2*(l+i)+3) latest196 ∘ Y)‖≤δ := by
  intro K i δ dp
  let k := 2*(l+i)+3
  let C := oldPairCost218 ν k
  let T := readCost218 B k
  let b := |ℓ|+1
  have cp : 0≤C := by unfold C oldPairCost218; positivity
  have tp : 0≤T := Real.sqrt_nonneg _
  have bp : 0<b := by unfold b; positivity
  let d := δ/(b*(T*C)+1)
  have small : 0<d := by unfold d; positivity
  have pay : b*(T*C)*d≤δ := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) small.le).trans_eq ?_
    exact mul_div_cancel₀ δ (by positivity : b*(T*C)+1≠0)
  have lim : ℓ<b := (le_abs_self _).trans_lt (lt_add_one _)
  filter_upwards [old_time_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i d small,
    scale.eventually_le_const lim,budget218 a scale ν k,eventually_gt_atTop 0] with n old sc sm hn
  obtain ⟨s,old⟩ := old
  refine ⟨s,?_⟩
  intro η F hf x hx y hy
  dsimp only
  rw [split_clock218 p (a n) s P Q K (start214 (l:=l) y) hn hb.le cw sw i,
    norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  have est := old_clock218 p (a n) s P Q K (start214 (l:=l) y) hn hb.le cw sw i sm small.le
    (old η F hf x hx y hy)
  rw [mul_assoc,mul_assoc] at pay
  exact (mul_le_mul sc est (norm_nonneg _) bp.le).trans pay

end
end SlabHeat3D.EulerSum
