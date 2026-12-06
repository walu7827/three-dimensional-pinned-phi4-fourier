import SlabHeat3D.Same220Join
import SlabHeat3D.Same220Error
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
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
/-- R24 (220), second line up to the interior replacement. Both
generator blocks are those of (221). The matrix is still on the slab. -/
theorem open_pair220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
      let z := wave220 p (a n) s B P Q K H w cw.continuous
      let U := W n s
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      let O := complexObservable (d:=2*(l+i)+2) p zero_le_one (a n) U
      let E := fun r => (n:ℝ) • (O (slots203 (Z i r) (drift214 U (ε n) P Q))-
        layerSame p zero_le_one (a n) (z i) r)-
        (n:ℝ) • layerDown p zero_le_one (a n) (z (i+1)) r
      ‖F E-((n:ℝ)*ε n^2) • F (fun r => O (slots203 (Z i r)
        (board211 P Q (energyDriftMatrix U)ᵀ-localMatrix203 U (2*B))))‖≤δ := by
  intro K i δ dp
  have tp : 0<δ/3 := by positivity
  filter_upwards [same_error220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ tp,
    third218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ tp,
    adjacent220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ tp,
    eventually_gt_atTop 0] with n b c d hn
  obtain ⟨s,b⟩ := b
  obtain ⟨_,c⟩ := c
  obtain ⟨_,d⟩ := d
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  let z := wave220 p (a n) s B P Q K H w cw.continuous
  have cy := layer_block_cont p zero_le_one (a n) (z (i+1)) (2*(l+(i+1)))
  have h := join_same220 (k:=2*(l+i)) p (a n) s hn hb.le P Q
    (state_cont214 (W n s) (ε n) P Q K H cw.continuous i) cy
  simp only [grade_eq213,ContinuousLinearMap.comp_apply] at h
  have eq := funext (block_state220 p (a n) s B P Q K H w cw.continuous i (2*(l+i)+2))
  rw [layerSame,eq]
  exact h.trans ((add_le_add (add_le_add (b η f hf x hx y hy) (c η f hf x hx y hy))
    (d η f hf x hx y hy)).trans_eq (by ring))

end
end SlabHeat3D.EulerSum
