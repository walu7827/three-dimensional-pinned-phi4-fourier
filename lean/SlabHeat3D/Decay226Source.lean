import SlabHeat3D.Decay226Select
import SlabHeat3D.Clock211Physical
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

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
/-- R24 (211). At fixed frequency and original layer l+1, both actual
inputs and both final weights work, with or without the true D action.
The tolerance is imposed on the original source pairing. -/
theorem physical211 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (η : ℝ) :
    ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
        ‖bracket196 p (a n) s B η x‖<t ∧
        ‖bracket196 p (a n) s B η (slots203 x (D206 ν))‖<t := by
  intro t tp
  obtain ⟨P₀,Q₀,_,approx⟩ := physical_clock211 p a scale hd aspect hb g hg u l (half_pos tp)
  obtain ⟨w,cw,_,sw,clock⟩ := approx η
  let valid := fun n (y : X n l) =>
    ∃ s : 3*ε n<ν^4,∃ f,
      (f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u) ∧
      ∃ x,(x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l) ∧
      (y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ))
  let read := fun n (y : X n l) => slabRead ν 1 (ε n) B (fun r =>
    complexObservable p zero_le_one (a n) (root222 (m:=m) p a n) (w r • y))
  have existsInput : ∀ᶠ n in atTop,∃ y,valid n y := by
    filter_upwards [clock] with n v
    obtain ⟨s,_⟩ := v
    let f := faceHessian (W n s) (η/n)
    let x := (slabV195 (W n s) B (η/n) (halfSlots f) l).val
    exact ⟨x,s,f,Or.inl rfl,x,Or.inl rfl,Or.inl rfl⟩
  have small : ∀ᶠ n in atTop,∀ y,valid n y → ‖read n y‖<t/2 := by
    apply select226 valid (fun n y => ‖read n y‖<t/2) existsInput
    intro y hy
    have inputs : inputs222 p a B g u l P₀ Q₀ y := by
      filter_upwards [hy] with n v
      obtain ⟨s,f,h⟩ := v
      exact ⟨s,η,f,h⟩
    exact (physical226 p a scale hd aspect lp hb g hg u l P₀ Q₀ w cw sw y inputs).eventually (gt_mem_nhds (half_pos tp))
  have close {z v : ℂ} (h : ‖z-v‖<t/2) (b : ‖v‖<t/2) : ‖z‖<t :=
    (norm_le_norm_sub_add z v).trans_lt ((add_lt_add h b).trans_eq (add_halves t))
  filter_upwards [clock,small] with n q b
  obtain ⟨s,q⟩ := q
  refine ⟨s,fun f hf x hx => ?_⟩
  have v := b x ⟨s,f,hf,x,hx,Or.inl rfl⟩
  have d := b _ ⟨s,f,hf,x,hx,Or.inr rfl⟩
  simp only [read,root_eq222 p a n s] at v d
  exact ⟨close (q f hf x hx).1 v,close (q f hf x hx).2 d⟩

end
end SlabHeat3D.EulerSum
