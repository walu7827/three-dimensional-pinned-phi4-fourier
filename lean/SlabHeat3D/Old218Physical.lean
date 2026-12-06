import SlabHeat3D.Old218Uniform
import SlabHeat3D.Old218Piece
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
theorem old_physical218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : Continuous w) :

    ∀ K i : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ r ∈ Icc (0:ℝ) B,∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,
        let Y := piece218 (W n s) (ε n) P Q K (start214 (l:=l) y) w i
        size193 σ (W n s) 0 e c (Y r)≤δ := by
  intro K i δ dp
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
  let Y := Real.exp (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)
  have pp := product_pos215 l K i
  have qp := q_pos215 l K i
  have lim := old_limit218 (X:=X) (Y:=Y) (L:=L) p P Q (2*(l+i)+3) hb
    (mul_nonneg bp hb.le) cp zp (by unfold X; positivity) (by unfold Y; positivity) dp
  filter_upwards [seed,op,small,growing_coupling_small ep S,t,aspect,lim,eventually_gt_atTop 0]
    with n v o sm smallε bn ar cut hn
  obtain ⟨s,h⟩ := v
  refine ⟨s,?_⟩
  intro η f hf x hx y hy r hr e old σ color
  dsimp only
  rw [piece_integral218 _ _ _ _ _ _ _ hn i hr.1]
  let H := start214 (l:=l) y
  let T := state214 (W n s) (ε n) P Q K H w i
  have np : 0≤(n:ℝ) := by positivity
  have win := mul_nonneg (sub_nonneg.mpr hr.2) np
  have time (t : ℝ) (ht : t ∈ Icc (0:ℝ) ((n:ℝ)*r)) :=
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg (ε n))).trans (window215 bn hr)
  have prior (t : ℝ) (ht : t ∈ Icc (0:ℝ) ((n:ℝ)*r)) :=
    (h η f hf x hx y hy K _ (back215 hn hr ht) 0 le_rfl
      (mul_nonneg (sub_nonneg.mpr (back215 hn hr ht).2) np)).2 i
  refine cut (m n) (a n) s ((n:ℝ)*r) (mul_nonneg np hr.1) (mul_le_mul_of_nonneg_left hr.2 np)
    (window215 bn hr) (o s) (fun t ht => d n (m n) ar _ (a n) (smallε _ sm) s t ht.1
      (ht.2.trans (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hr.2 np)))
    (fun t ht => (outer n (m n) (a n) s t ht.1 (time t ht) 0).1)
    (fun t ht => (outer n (m n) (a n) s t ht.1 (time t ht) 0).2)
    (fun t => Real.exp (-damping214 l K (i+1)*t/n)) (by fun_prop) ?_
    (fun t => symSlots (T (r-t/n)))
    (symMap215.continuous.comp ((state_cont214 (W n s) (ε n) P Q K H cw i).comp (by fun_prop)))
    (fun t ht => (sym_layer_size _).trans (prior t ht).1) ?_ ?_ e old σ color
  · intro t ht
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (damping_pos215 ..)) ht.1) np
  · intro t ht
    apply reads215.sym hn
    intro j layout τ d'
    simpa only [delay193,add_zero,Real.one_rpow,mul_one] using (prior t ht).2 layout τ d'
  · intro t ht
    apply reads215.sym hn
    exact ((h η f hf x hx y hy K _ (back215 hn hr ht) t ht.1
      (by simpa using (delay_window215 hn win ht).1)).2 i).2

include scale hd aspect in
/-- After (217), at each fixed depth and cutoff. The two readings are
uniform in r, frequency, allowed inputs, layouts, shifts and colors. -/
theorem old_time_physical218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K i : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ r ∈ Icc (0:ℝ) B,∀ e : MarkLayout (2*(l+i)+3+3) (2*(l+i)+3+1),
      (∃ j : Fin 2,3≤(e (.inl j)).val) → ∀ σ c,
        let Y := piece218 (W n s) (ε n) P Q K (start214 (l:=l) y) w i
        size193 σ (W n s) 0 e c (Y r)≤δ ∧ size193 σ (W n s) 0 e c (deriv Y r)≤δ := by
  intro K i δ dp
  filter_upwards [old_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous K i δ dp,
    old_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w)
      (cw.continuous_deriv (by simp)) K i δ dp] with n v q
  obtain ⟨s,h⟩ := v
  obtain ⟨_,j⟩ := q
  refine ⟨s,?_⟩
  intro η f hf x hx y hy r hr e old σ color
  refine ⟨h η f hf x hx y hy r hr e old σ color,?_⟩
  rw [(piece_deriv218 (W n s) (ε n) P Q K (start214 (l:=l) y) cw sw i r).deriv]
  exact j η f hf x hx y hy r hr e old σ color

end
end SlabHeat3D.EulerSum
