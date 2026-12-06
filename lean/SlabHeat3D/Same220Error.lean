import SlabHeat3D.Same220Limit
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
/-- Apply (212) to the actual same-degree error and its velocity. -/
theorem same_error220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (residual_same220 p (a n) s ∘ Z i)‖≤δ := by
  intro K i δ dp
  have cd := cw.continuous_deriv (by simp)
  obtain ⟨c,_,_,_,u₁⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨d,_,_,_,u₂⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w) cd
  let k := 2*(l+i)
  let A := fun c : ℝ => Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
  let T := fun c : ℝ => Real.exp (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*delay193 0
  have ap (z) : 0≤A z := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  have tp (z) : 0≤T z := mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (product_pos215 ..).le (q_pos215 ..).le)) (delay193_pos le_rfl).le
  let R := fun z => A z+T z
  have rp (z) : 0≤R z := add_nonneg (ap z) (tp z)
  have ez := coupling198 a scale
  obtain ⟨v,vp,pay⟩ := tune220 ((|ℓ|+1)*clockCost220 B) dp
  filter_upwards [u₁,u₂,uniform_same220 (m:=m) p a ez k (rp c) vp,
    uniform_same220 (m:=m) p a ez k (rp d) vp,
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _)),eventually_gt_atTop 0]
    with n q j b e sc hn
  obtain ⟨s,q⟩ := q
  obtain ⟨_,j⟩ := j
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  let F := residual_same220 (n:=n) (M:=m n) (k:=k) p (a n) s
  have sym := seed_sym214 (W n s) B (η/n) (halfSlots f) P₀ Q₀ hx hy
  have h := clock_bound220 p (a n) hn hb.le
    (F.continuous.comp (state_cont214 (W n s) (ε n) P Q K H cd i))
    (fun r => F.hasFDerivAt.comp_hasDerivAt r
      (state_deriv218 (W n s) (ε n) P Q K H cw sw i r)) (mul_nonneg (sq_nonneg (ε n)) vp.le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left (h ?_) (Nat.cast_nonneg n)).trans ?_
  · intro r hr
    have win := mul_nonneg (sub_nonneg.mpr hr.2) (Nat.cast_nonneg (α:=ℝ) n)
    have sep (z : ℝ) (X : ComplexSlots (SlabCoord (Site n (m n))) (k+4))
        (h : layerSize X≤A z ∧ reads215 (W n s) 0 X (T z)) :
        separated220 (W n s) (R z) X :=
      ⟨h.1.trans (le_add_of_nonneg_right (tp z)),fun m u v =>
        (h.2 m u v).trans (le_add_of_nonneg_left (ap z))⟩
    exact ⟨b s ⟨_,state_sym214 (W n s) (ε n) P Q K H w cw.continuous sym i r⟩
      (sep c _ ((q η f hf x hx y hy K r hr 0 le_rfl win).2 i)),
      e s ⟨_,state_sym214 (W n s) (ε n) P Q K H (deriv w) cd sym i r⟩
      (sep d _ ((j η f hf x hx y hy K r hr 0 le_rfl win).2 i))⟩
  · have cp : 0≤clockCost220 B := Real.sqrt_nonneg _
    exact (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sc cp) vp.le).trans pay)

end
end SlabHeat3D.EulerSum
