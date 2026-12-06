import SlabHeat3D.Energy220Uniform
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
/-- R24 (220), third line with positive return loss. Uniform in time,
also for the derivative of every fixed layer. -/
theorem third220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z i r ∨ v=deriv (Z i) r →
        |energy220 v (slots203 v (ret218 (W n s) B))-
          energy220 v (slots203 v (lossBoard220 ν))|≤t := by
  intro K i t tp
  obtain ⟨b,bp,q⟩ := tensor_same220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  filter_upwards [q,uniform_return220 p a scale hd aspect hb (2*(l+i)+3) bp tp] with n e d
  obtain ⟨s,h⟩ := e
  refine ⟨s,fun η f hf x hx y hy => ?_⟩
  dsimp only
  intro r hr v hv
  have z := d s v (h η f hf x hx y hy r hr v hv)
  exact z

include scale hd aspect in
/-- R24 (220), fourth line with the periodic tolerance chosen in (211). Uniform in time,
also for the derivative of every fixed layer. -/
theorem fourth220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) {δ : ℝ}
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) :
    ∀ K i : ℕ,∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z i r ∨ v=deriv (Z i) r →
        energy220 v (slots203 v (board211 P Q (energyDriftMatrix (W n s))ᵀ))≤
          -energy220 v (slots203 v (lossBoard220 ν))+
          ((2*(l+i)+4:ℕ):ℝ)*δ*(((2*(l+i)+4).factorial:ℝ)*layerSize v^2)+t := by
  intro K i t tp
  obtain ⟨b,_,q⟩ := tensor_same220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  filter_upwards [q,uniform_poly220 (m:=m) p a scale P Q approx (2*(l+i)+3) b tp] with n e d
  obtain ⟨s,h⟩ := e
  refine ⟨s,fun η f hf x hx y hy => ?_⟩
  dsimp only
  intro r hr v hv
  have z := d s v (h η f hf x hx y hy r hr v hv)
  rw [energy_self220] at z
  exact z

end
end SlabHeat3D.EulerSum
