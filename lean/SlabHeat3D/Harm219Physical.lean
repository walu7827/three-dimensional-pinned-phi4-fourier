import SlabHeat3D.Harm219Point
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
/-- R24 (219) with its pointwise version for (204). Fix the retained
level and damping cutoff before taking the size limit. -/
theorem physical219 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let X := fun r => harmonicAction (W n s)
        (state214 (W n s) (ε n) P Q K (start214 (l:=l) y) w i r)
      gradeH1218 B X≤C/Real.sqrt n ∧
      ∀ r ∈ Icc (0:ℝ) B,layerSize (X r)≤C/Real.sqrt n ∧ layerSize (deriv X r)≤C/Real.sqrt n := by
  obtain ⟨A,ap,h⟩ := point219 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  obtain ⟨E,ep,v⟩ := point219 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w)
    (contDiff_infty_iff_deriv.mp cw).2 (tsupport_deriv_subset.trans sw) K i
  let T := timeFactor218 B (2*(l+i)+4)
  have mp : 1≤max 1 T := le_max_left ..
  have pos := add_nonneg ap ep
  refine ⟨max 1 T*(A+E),mul_nonneg (zero_le_one.trans mp) pos,?_⟩
  filter_upwards [h,v,eventually_gt_atTop 0] with n q z hn
  obtain ⟨s,q⟩ := q
  obtain ⟨_,z⟩ := z
  refine ⟨s,?_⟩
  intro η f hf x hx y hy X
  let H := start214 (l:=l) y
  let Z := state214 (W n s) (ε n) P Q K H
  let L := grade214 (energyDriftMatrix (W n s))ᵀ (2*(l+i)+3)
  have sn : 0<Real.sqrt n := by positivity
  have eq (t : SlotLevel n (m n) l i) : harmonicAction (W n s) t=L t :=
    (harmonic_grade219 _ _).symm
  have val : X=fun r => L (Z w i r) := funext fun r => eq _
  have b (r : ℝ) (hr : r ∈ Icc (0:ℝ) B) :
      layerSize (L (Z w i r))≤(A+E)/Real.sqrt n ∧
      layerSize (L (Z (deriv w) i r))≤(A+E)/Real.sqrt n := by
    rw [←eq,←eq]
    exact ⟨(le_div_iff₀' sn).mpr ((q η f hf x hx y hy r hr).trans (le_add_of_nonneg_right ep)),
      (le_div_iff₀' sn).mpr ((z η f hf x hx y hy r hr).trans (le_add_of_nonneg_left ap))⟩
  rw [val]
  constructor
  · refine (map_bound218 (W n s) (ε n) P Q K H hb.le cw sw i L (div_nonneg pos sn.le) b).trans ?_
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 T) pos) sn.le
  · rw [map_deriv218 (W n s) (ε n) P Q K H cw sw i L]
    intro r hr
    have le := div_le_div_of_nonneg_right (le_mul_of_one_le_left pos mp) sn.le
    exact ⟨(b r hr).1.trans le,(b r hr).2.trans le⟩

end
end SlabHeat3D.EulerSum
