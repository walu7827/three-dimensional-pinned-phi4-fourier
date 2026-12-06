import SlabHeat3D.Same220Replace
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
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
/-- R24 (220), second line. The frequency remains arbitrary. The
coefficient is the prescribed limit and both matrices are periodic. -/
theorem second220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
      ‖F E-ℓ • F (fun r => O (slots203 (Z i r)
        (board211 P Q (bareSpin ν)ᵀ-D206 ν)))‖≤δ := by
  intro K i δ dp
  obtain ⟨b,bp,h⟩ := tensor_same220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  filter_upwards [h,open_pair220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ (half_pos dp),
    replace_same220 p a scale (2*(l+i)+1) hd aspect hb P Q bp (half_pos dp)] with n v j q
  obtain ⟨s,v⟩ := v
  obtain ⟨_,j⟩ := j
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  let Z := state214 (W n s) (ε n) P Q K H w
  have dx := state_deriv218 (W n s) (ε n) P Q K H cw sw i
  have cv := state_cont214 (W n s) (ε n) P Q K H (cw.continuous_deriv (by simp)) i
  have r := q s (Z i) _ cv dx (fun t ht z hz =>
    v η f hf x hx y hy t ht z (by rw [(dx t).deriv]; exact hz))
  dsimp only at r
  simp only [read218,Function.comp_def,grade_eq213] at r
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (j η f hf x hx y hy) r).trans_eq (add_halves δ))

end
end SlabHeat3D.EulerSum
