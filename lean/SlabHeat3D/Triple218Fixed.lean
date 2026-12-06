import SlabHeat3D.Triple218Shift
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
section
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)

/-- Freeze the incoming tensor, retaining the full small matrix drift. -/
def fixed218 (U : Mat) (ε : ℝ) (P Q : RealPoly211) (T : ℝ) (x : X) :=
  ∫ t in Icc (0:ℝ) T,newAction218 U (NormedSpace.exp (t • drift214 U ε P Q)) x

end

open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
theorem shift_physical218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :

    ∃ A : ℝ,0≤A ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      ∀ r ∈ Icc (0:ℝ) B,∀ T : ℝ,0≤T → T≤B*n →
        layerSize (short218 (W n s) (ε n) P Q K H w i T r-
          fixed218 (W n s) (ε n) P Q T (state214 (W n s) (ε n) P Q K H w i r))≤A*(T/n) := by
  have cd := cw.continuous_deriv (by simp)
  obtain ⟨c,_,_,_,seed⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w) cd
  obtain ⟨L,_,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨E,C,ep,_,cp,d⟩ := slab_position_decay p hb.le hd
  obtain ⟨S,_,small⟩ := board190_scale a scale
  let b := |ℓ|+1
  have bp : 0≤b := by unfold b; positivity
  have t : ∀ᶠ n : ℕ in atTop,(n:ℝ)*ε n^2≤b :=
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _))
  obtain ⟨Z,zp,outer⟩ := outside_cost215 p P Q (b*B)
  let D₀ := Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
  have dp : 0≤D₀ := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  let k := 2*(l+i)+3
  refine ⟨newCost218 ν (b*B) L C Z D₀ k*13,
    mul_nonneg (newCost_nonneg218 cp zp dp _) (by norm_num),?_⟩
  filter_upwards [seed,op,small,growing_coupling_small ep S,t,aspect,eventually_gt_atTop 0]
    with n v o sm smallε bn ar hn
  obtain ⟨s,h⟩ := v
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H r hr T tp win
  have bound (u' : ℝ) (hu : u'≤B) :
      layerSize (state214 (W n s) (ε n) P Q K H (deriv w) i u')≤D₀ := by
    rcases le_total u' 0 with z|z
    · rw [past_zero214 _ _ _ _ _ _ _ (tsupport_deriv_subset.trans sw) i z,
        ←pack_norm204,map_zero,norm_zero]
      exact dp
    exact ((h η f hf x hx y hy K u' ⟨z,hu⟩ 0 le_rfl
      (mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg n))).2 i).1
  have dx := state_deriv218 (W n s) (ε n) P Q K H cw sw i
  refine (shift_integral218 (r:=r) (k:=k) (drift214 (W n s) (ε n) P Q) (W n s)
    (state_cont214 (W n s) (ε n) P Q K H cw.continuous i) tp
    (newCost_nonneg218 (ν:=ν) (b:=b*B) (L:=L) cp zp (show 0≤D₀*(T/n) by positivity) k) ?_).trans_eq ?_
  · intro t ht
    have endt := ht.2.trans win
    have ts : ε n^2*t≤b*B := by
      refine (mul_le_mul_of_nonneg_left endt (sq_nonneg _)).trans ?_
      rw [mul_comm B (n:ℝ)]
      exact window215 bn ⟨hb.le,le_rfl⟩
    have shift := (shift_size218 (k:=k) dx bound hr.2 (div_nonneg ht.1 (Nat.cast_nonneg n))).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht.2 (Nat.cast_nonneg n)) dp)
    exact new_decay218 p (a n) s P Q ht.1 (mul_nonneg bp hb.le) cp zp ts (o s)
      (fun z hz => d n (m n) ar _ (a n) (smallε _ sm) s z hz.1 (hz.2.trans endt))
      (outer n (m n) (a n) s t ht.1 ts 0).1 _ shift
  · unfold newCost218
    ring

end
end SlabHeat3D.EulerSum
