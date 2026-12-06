import SlabHeat3D.Ret218Limit
import SlabHeat3D.Harm219Point
import SlabHeat3D.Tower214Seed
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
/-- The actual physical frequency stays arbitrary. The auxiliary zero
in (202) just records the stronger unshifted harmonic estimate (219). -/
theorem return_input218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :

    ∃ b : ℝ,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,tensorEstimate201 (W n s) 0 (Z i r) b := by
  obtain ⟨A,_,harm⟩ := point219 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  obtain ⟨c,_,full⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  let D₀ := Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
  refine ⟨max D₀ A,?_⟩
  filter_upwards [harm,full,eventually_gt_atTop 0] with n h v hn
  obtain ⟨s,h⟩ := h
  obtain ⟨_,v⟩ := v
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H Z r hr
  refine ⟨(v η f hf x hx y hy K i r hr).trans (le_max_left ..),?_⟩
  rw [zero_div,abs_zero,add_zero,←div_eq_inv_mul,le_div_iff₀' (by positivity : 0<Real.sqrt n)]
  exact (h η f hf x hx y hy r hr).trans (le_max_right ..)

include scale hd aspect in
theorem integral_return218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :

    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,layerSize (newIntegral218 (W n s) (ε n) P Q K H w i r-
        slots203 (Z i r) (baseReturn218 (W n s) B))≤δ := by
  intro δ dp
  obtain ⟨b,est⟩ := return_input218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  obtain ⟨T,freeze,limit⟩ := ((freeze_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw
    K i _ (half_pos dp)).and
    (return_limit218 (m:=m) p a scale hd aspect hb P Q (2*(l+i)+3) b (half_pos dp))).exists
  filter_upwards [est,freeze,limit] with n v q cut
  obtain ⟨s,v⟩ := v
  obtain ⟨_,q⟩ := q
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H Z r hr
  have sym := state_sym214 (W n s) (ε n) P Q K H w cw.continuous
    (seed_sym214 (W n s) B (η/n) (halfSlots f) P₀ Q₀ hx hy) i r
  have short := (q η f hf x hx y hy r hr).1
  have long := cut s (Z i r) sym (v η f hf x hx y hy r hr)
  let z := fixed218 (W n s) (ε n) P Q T (Z i r)
  rw [show newIntegral218 (W n s) (ε n) P Q K H w i r-slots203 (Z i r) (baseReturn218 (W n s) B)=
    (newIntegral218 (W n s) (ε n) P Q K H w i r-z)+(z-slots203 (Z i r) (baseReturn218 (W n s) B)) by abel]
  exact (add_size202 _ _).trans ((add_le_add short long).trans_eq (add_halves δ))

end
end SlabHeat3D.EulerSum
