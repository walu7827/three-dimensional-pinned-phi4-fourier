import SlabHeat3D.Triple218Short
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
private theorem short_input218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : Continuous w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :

    ∃ A : ℝ,0≤A ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      ∀ r ∈ Icc (0:ℝ) B,∀ T : ℝ,0≤T →
        layerSize (newIntegral218 (W n s) (ε n) P Q K H w i r-
          short218 (W n s) (ε n) P Q K H w i T r)≤A*(delay193 T+damping214 l K (i+1)/n*T) := by
  obtain ⟨c,_,_,_,seed⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  obtain ⟨L,_,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨E,C,ep,_,cp,d⟩ := slab_position_decay p hb.le hd
  obtain ⟨S,_,small⟩ := board190_scale a scale
  let b := |ℓ|+1
  have bp : 0≤b := by unfold b; positivity
  have t : ∀ᶠ n : ℕ in atTop,(n:ℝ)*ε n^2≤b :=
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _))
  obtain ⟨Z,zp,outer⟩ := outside_cost215 p P Q (b*B)
  let X := Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
  have xp : 0≤X := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  refine ⟨13*newCost218 ν (b*B) L C Z X (2*(l+i)+3),
    mul_nonneg (by norm_num) (newCost_nonneg218 cp zp xp _),?_⟩
  filter_upwards [seed,op,small,growing_coupling_small ep S,t,aspect,eventually_gt_atTop 0]
    with n v o sm smallε bn ar hn
  obtain ⟨s,h⟩ := v
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H r hr T tp
  exact short_board218 (ε n) P Q K H w p (a n) s hn bp cp zp xp bn (o s)
    (fun t ht => d n (m n) ar _ (a n) (smallε _ sm) s t ht.1 ht.2)
    (fun t ht bound => (outer n (m n) (a n) s t ht bound 0).1) cw sw i
    (fun v hv => ((h η f hf x hx y hy K v hv 0 le_rfl
      (mul_nonneg (sub_nonneg.mpr hv.2) (Nat.cast_nonneg n))).2 i).1) hr tp

include scale hd aspect in
/-- R24 (218), truncation and removal of the scalar damping, including
the derivative of the full integral. First choose T, then take n large.
The same bound works when nr is smaller than T. -/
theorem short_physical218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :

    ∃ A : ℝ,0≤A ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      ∀ r ∈ Icc (0:ℝ) B,∀ T : ℝ,0≤T →
        layerSize (newIntegral218 (W n s) (ε n) P Q K H w i r-
          short218 (W n s) (ε n) P Q K H w i T r)≤A*(delay193 T+damping214 l K (i+1)/n*T) ∧
        layerSize (deriv (newIntegral218 (W n s) (ε n) P Q K H w i) r-
          short218 (W n s) (ε n) P Q K H (deriv w) i T r)≤A*(delay193 T+damping214 l K (i+1)/n*T) := by
  obtain ⟨A,ap,h⟩ := short_input218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous sw K i
  obtain ⟨C,cp,v⟩ := short_input218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w)
    (cw.continuous_deriv (by simp)) (tsupport_deriv_subset.trans sw) K i
  refine ⟨max A C,ap.trans (le_max_left ..),?_⟩
  filter_upwards [h,v,eventually_gt_atTop 0] with n q z hn
  obtain ⟨s,q⟩ := q
  obtain ⟨_,z⟩ := z
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H r hr T tp
  have dp := damping_pos215 l K (i+1)
  have pos := add_nonneg (delay193_pos tp).le
    (mul_nonneg (div_nonneg dp (Nat.cast_nonneg (α:=ℝ) n)) tp)
  rw [(new_deriv218 (W n s) (ε n) P Q K H hn cw sw i r).deriv]
  exact ⟨(q η f hf x hx y hy r hr T tp).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) pos),
    (z η f hf x hx y hy r hr T tp).trans (mul_le_mul_of_nonneg_right (le_max_right ..) pos)⟩

end
end SlabHeat3D.EulerSum
