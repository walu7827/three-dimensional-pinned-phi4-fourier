import SlabHeat3D.Same220Physical
import SlabHeat3D.Haar205Board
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
/-- Use the zero frequency parameter of the R23 input bound. The
actual frequency remains arbitrary because (219) already gives the
harmonic estimate with no frequency loss. -/
theorem tensor_same220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K i : ℕ,∃ b : ℝ,0≤b ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z i r ∨ v=deriv (Z i) r →
        tensorEstimate201 (W n s) 0 v b := by
  intro K i
  obtain ⟨c,_,q⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨d,_,j⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (cw.continuous_deriv (by simp))
  obtain ⟨A,ap,b⟩ := point219 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  obtain ⟨E,_,e⟩ := point219 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w)
    (contDiff_infty_iff_deriv.mp cw).2 (tsupport_deriv_subset.trans sw) K i
  let R := fun t : ℝ => Real.exp (t*((i:ℝ)+1)^6)*product215 l K i
  let C := max (max A E) (max (R c) (R d))
  have ae : max A E≤C := le_max_left ..
  have cd : max (R c) (R d)≤C := le_max_right ..
  refine ⟨C,ap.trans ((le_max_left ..).trans ae),?_⟩
  filter_upwards [q,j,b,e,eventually_gt_atTop 0] with n q j b e hn
  obtain ⟨s,q⟩ := q
  obtain ⟨_,j⟩ := j
  obtain ⟨_,b⟩ := b
  obtain ⟨_,e⟩ := e
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  intro r hr v hv
  have h : layerSize v≤C ∧ Real.sqrt n*layerSize (harmonicAction (W n s) v)≤C := by
    rcases hv with rfl|rfl
    · exact ⟨(q η f hf x hx y hy K i r hr).trans ((le_max_left ..).trans cd),
        (b η f hf x hx y hy r hr).trans ((le_max_left ..).trans ae)⟩
    · rw [(state_deriv218 (W n s) (ε n) P Q K (start214 (l:=l) y) cw sw i r).deriv]
      exact ⟨(j η f hf x hx y hy K i r hr).trans ((le_max_right ..).trans cd),
        (e η f hf x hx y hy r hr).trans ((le_max_right ..).trans ae)⟩
  refine ⟨h.1,?_⟩
  rw [zero_div,abs_zero,add_zero,le_inv_mul_iff₀ (by positivity)]
  exact h.2

end
end SlabHeat3D.EulerSum
