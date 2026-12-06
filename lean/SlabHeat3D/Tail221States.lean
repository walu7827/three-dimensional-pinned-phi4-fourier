import SlabHeat3D.Tail221Read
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
/-- One (215) constant for the two drives, chosen before the board,
frequency and level. The derivative is needed in (212). -/
theorem states221 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) :
    ∃ c : ℝ,0≤c ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ K i : ℕ,∀ r ∈ Icc (0:ℝ) B,
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H
      let d := Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
      layerSize (Z w i r)≤d ∧ layerSize (Z (deriv w) i r)≤d := by
  obtain ⟨c,cp,h⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨d,_,j⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (cw.continuous_deriv (by simp))
  refine ⟨max c d,cp.trans (le_max_left ..),?_⟩
  filter_upwards [h,j] with n h j
  obtain ⟨s,h⟩ := h
  obtain ⟨_,j⟩ := j
  refine ⟨s,fun η f hf x hx y hy K i r hr => ?_⟩
  have b (v : ℝ) (q : v≤max c d) :
      Real.exp (v*((i:ℝ)+1)^6)*product215 l K i≤
      Real.exp (max c d*((i:ℝ)+1)^6)*product215 l K i :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right q (by positivity))) (product_pos215 ..).le
  exact ⟨(h η f hf x hx y hy K i r hr).trans (b c (le_max_left ..)),
    (j η f hf x hx y hy K i r hr).trans (b d (le_max_right ..))⟩

end
end SlabHeat3D.EulerSum
