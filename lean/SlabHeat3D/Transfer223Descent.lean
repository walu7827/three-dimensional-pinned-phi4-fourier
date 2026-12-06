import SlabHeat3D.Limit222Physical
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
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
/-- Keep the pointwise bound from the proof of (218) before passing
to the factorial H¹ norm. This also applies with w replaced by w'. -/
theorem descent223 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (i : ℕ) {d : ℝ} (dp : 0<d) :
    ∀ᶠ n in atTop,∀ r ∈ Icc (0:ℝ) B,
      layerSize (secondError218 (root222 p a n) (ε n) P Q K
        (start214 (l:=l) (y n)) w B i r)≤ε n*d := by
  let C := tripleCost218 ν (2*(l+i)+3)+6
  have cp : 0<C := add_pos_of_nonneg_of_pos (tripleCost_nonneg218 ..) (by norm_num)
  have tp := div_pos dp cp
  filter_upwards [hy,old_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w
    cw.continuous K i _ tp,integral_return218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    w cw sw K i _ tp,eventually_gt_atTop 0] with n input old ret hn
  obtain ⟨s,η,f,hf,x,hx,hy'⟩ := input
  obtain ⟨_,old⟩ := old
  obtain ⟨_,ret⟩ := ret
  rw [root_eq222 p a n s]
  intro r hr
  exact (second_point218 (ε n) P Q K (start214 (l:=l) (y n)) w p (a n) s hn cw.continuous
    sw i hr.1 (old η f hf x hx (y n) hy' r hr) (ret η f hf x hx (y n) hy' r hr)).trans_eq
      (congrArg (fun z => ε n*z) (mul_div_cancel₀ d cp.ne'))

end
end SlabHeat3D.EulerSum
