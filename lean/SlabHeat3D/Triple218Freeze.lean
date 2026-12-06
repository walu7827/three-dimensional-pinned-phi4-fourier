import SlabHeat3D.Triple218Fixed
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

private theorem cut_scale218 {A C d δ : ℝ} (dp : 0<δ) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n : ℕ in atTop,
      A*(delay193 T+d/n*T)+C*(T/n)≤δ := by
  have lim : Tendsto (fun T => A*delay193 T) atTop (𝓝 0) := by
    simpa using delay193_atTop.const_mul A
  filter_upwards [lim.eventually (gt_mem_nhds dp)] with T ht
  have small (v : ℝ) : Tendsto (fun n : ℕ => v/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q : Tendsto (fun n : ℕ => A*(delay193 T+d/n*T)+C*(T/n)) atTop
      (𝓝 (A*delay193 T)) := by
    simpa using ((tendsto_const_nhds (x:=delay193 T) |>.add
      ((small d).mul_const T)).const_mul A).add ((small T).const_mul C)
  exact q.eventually_le_const ht

private theorem join_cut218 {n M k : ℕ} [NeZero M]
    {x y z : ComplexSlots (SlabCoord (Site n M)) (k+1)} {a b δ : ℝ}
    (h : layerSize (x-y)≤a) (v : layerSize (y-z)≤b) (pay : a+b≤δ) :
    layerSize (x-z)≤δ := by
  refine le_trans ?_ ((add_le_add h v).trans pay)
  rw [show x-z=x-y+(y-z) by abel,←pack_norm204,map_add,←pack_norm204,←pack_norm204]
  exact norm_add_le _ _

include scale hd aspect in
/-- The truncation, scalar damping and time translation steps in R24
(218). First choose a sufficiently large fixed time cutoff. Then take
the board large, uniformly in all displayed inputs and macroscopic
times. Both fixed integrals retain the full one-body drift. -/
theorem freeze_physical218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :

    ∀ δ : ℝ,0<δ → ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w i
      let R := newIntegral218 (W n s) (ε n) P Q K H w i
      ∀ r ∈ Icc (0:ℝ) B,
        layerSize (R r-fixed218 (W n s) (ε n) P Q T (Z r))≤δ ∧
        layerSize (deriv R r-fixed218 (W n s) (ε n) P Q T (deriv Z r))≤δ := by
  intro δ dp
  obtain ⟨A,_,short⟩ := short_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  obtain ⟨C,_,shift⟩ := shift_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i
  obtain ⟨D',_,shift'⟩ := shift_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (contDiff_infty_iff_deriv.mp cw).2 (tsupport_deriv_subset.trans sw) K i
  filter_upwards [cut_scale218 (A:=A) (C:=C) (d:=damping214 l K (i+1)) dp,
    cut_scale218 (A:=A) (C:=D') (d:=damping214 l K (i+1)) dp,eventually_ge_atTop 0]
    with T pay pay' tp
  have win : Tendsto (fun n : ℕ => B*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [short,shift,shift',pay,pay',win.eventually (eventually_ge_atTop T)]
    with n h v j small small' bound
  obtain ⟨s,h⟩ := h
  obtain ⟨_,v⟩ := v
  obtain ⟨_,j⟩ := j
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H Z R r hr
  have q := h η f hf x hx y hy r hr T tp
  change _ ∧ layerSize (deriv R r-fixed218 (W n s) (ε n) P Q T
    (deriv (state214 (W n s) (ε n) P Q K H w i) r))≤δ
  rw [(state_deriv218 (W n s) (ε n) P Q K H cw sw i r).deriv]
  exact ⟨join_cut218 q.1 (v η f hf x hx y hy r hr T tp bound) small,
    join_cut218 q.2 (j η f hf x hx y hy r hr T tp bound) small'⟩

end
end SlabHeat3D.EulerSum
