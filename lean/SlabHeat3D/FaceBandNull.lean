import SlabHeat3D.Bulk205Cut
import SlabHeat3D.Band204Limit

/-! # M3, Lemma le:fibre: face bands of an approximate null vector

Paper (proof of Lemma le:fibre): "The hypothesis gives, at each fixed
time, a vanishing two-leg loss, and the single-leg loss is controlled by
it; the layer-by-layer argument of Lemma le:face-band then gives the
face-band statement."

`Band204*` runs the layer-by-layer argument for tensors with the rate
`(1/√n+|η/n|)b` of (201). Here the only hypothesis is `|C x|=o(1)`: the
filter sends `n→∞` and the size `τ` of `C x` to zero. The steps are those
of Lemma le:face-band.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false
variable {ν b : ℝ}

/-- A board with a tensor `x`, a marked slot and a bound `τ` for `|C x|`. -/
structure NullBoard (ν b : ℝ) where
  n : ℕ
  M : ℕ
  nz : NeZero M
  ε : ℝ
  p : 0<ν
  a : 0≤ε
  s : 3*ε<ν^4
  k : ℕ
  h : Fin (k+1)
  x : ComplexSlots (SlabCoord (Site n M)) (k+1)
  τ : ℝ
  size : letI := nz
         layerSize x≤b
  null : letI := nz
         layerSize (harmonicAction (hartreeEnergyRoot n M p zero_le_one a s) x)≤τ

attribute [instance] NullBoard.nz

local notation "W" => NullBoard ν b
local notation "R" => fun u : W => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s
local notation "H" => fun u : W => physicalHartree u.n u.M u.p zero_le_one u.a u.s
local notation "C" => fun u : W => (energyDriftMatrix (R u))ᵀ
local notation "L" => comap (fun u : W => u.n) atTop ⊓ comap (fun u : W => u.τ) (𝓝 0)
local notation "Z" => (u : W) → Matrix (SlabCoord (Site u.n u.M)) (SlabCoord (Site u.n u.M)) ℝ

theorem null_n : Tendsto (fun u : W => u.n) L atTop := tendsto_comap.mono_left inf_le_left
theorem null_tau : Tendsto (fun u : W => u.τ) L (𝓝 0) := tendsto_comap.mono_left inf_le_right

/-- A family of one-leg matrices whose action on the marked slot vanishes. -/
def SmallNull (A : Z) : Prop :=
  Tendsto (fun u : W => layerSize (leg194 (A u) u.h u.x)) L (𝓝 0)

theorem small_null_iff (A : Z) : SmallNull A ↔
    ∀ δ : ℝ,0<δ → ∀ᶠ u in L,layerSize (leg194 (A u) u.h u.x)<δ := by
  rw [SmallNull,Metric.tendsto_nhds]
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (layer_size_nonneg _)]

theorem SmallNull.eq {A B : Z} (h : SmallNull A) (e : ∀ᶠ u in L,A u=B u) : SmallNull B :=
  Tendsto.congr' (e.mono fun _ w => by rw [w]) h

theorem SmallNull.add {A B : Z} (h : SmallNull A) (g : SmallNull B) :
    SmallNull (fun u => A u+B u) := by
  rw [small_null_iff] at h g ⊢
  intro δ d
  filter_upwards [h _ (half_pos d),g _ (half_pos d)] with u v w
  have q := (mark204 u.h u.x).map_add (A u) (B u)
  change leg194 _ _ _=leg194 _ _ _+leg194 _ _ _ at q
  rw [q]
  exact (add_size202 _ _).trans_lt (by linarith)

theorem SmallNull.sub {A B : Z} (h : SmallNull A) (g : SmallNull B) :
    SmallNull (fun u => A u-B u) := by
  rw [small_null_iff] at h g ⊢
  intro δ d
  filter_upwards [h _ (half_pos d),g _ (half_pos d)] with u v w
  have q := (mark204 u.h u.x).map_sub (A u) (B u)
  change leg194 _ _ _=leg194 _ _ _-leg194 _ _ _ at q
  rw [q]
  exact (sub201 _ _).trans_lt (by linarith)

theorem SmallNull.left {A : Z} (h : SmallNull A) (B : Z) (c : ℝ)
    (e : ∀ u,‖B u‖≤c) : SmallNull (fun u => B u*A u) := by
  unfold SmallNull at *
  have q := h.const_mul c
  rw [mul_zero] at q
  refine squeeze_zero (fun _ => layer_size_nonneg _) (fun u => ?_) q
  rw [compose203]
  exact (leg_size202 ..).trans (mul_le_mul_of_nonneg_right (e u) (layer_size_nonneg _))

/-- A single board satisfies (201) with a suitable frequency; only the
size bound of (201) is used through this. -/
theorem null_tensor (u : W) (hn : 0<u.n) (hb : 0<b) :
    ∃ η,tensorEstimate201 (R u) η u.x b := by
  refine ⟨u.n*(layerSize (harmonicAction (R u) u.x)/b),u.size,?_⟩
  have np : (0:ℝ)<u.n := Nat.cast_pos.2 hn
  have q : 0≤layerSize (harmonicAction (R u) u.x)/b := div_nonneg (layer_size_nonneg _) hb.le
  rw [mul_div_cancel_left₀ _ np.ne',abs_of_nonneg q,add_mul,div_mul_cancel₀ _ hb.ne']
  have : 0≤(Real.sqrt u.n)⁻¹*b := by positivity
  linarith

/-- Every fixed time derivative at zero vanishes on both momentum faces. -/
theorem null_zero (hb : 0<b) (r : ℕ) :
    SmallNull (fun u : W => mom204 (mask204 0)*C u^r) := by
  rw [small_null_iff]
  intro δ hd
  have cp := zero_le_one.trans (drift_cost_one (ν:=ν) (g:=1) zero_le_one)
  obtain ⟨μ,mp,w⟩ := jets204 (fun j => driftCost ν 1^j*|b|) (fun j => by positivity) r hd
  have ep : 0<μ/(b+1) := by positivity
  filter_upwards [null_n.eventually (eventually_gt_atTop 0),null_tau.eventually (gt_mem_nhds ep)]
    with u hn v
  obtain ⟨η,hx⟩ := null_tensor u hn hb
  let A := mom204 (mask204 0 : Matrix (Site u.n u.M) (Site u.n u.M) ℝ)
  let f := fun j : ℕ => fun t => pack204 (leg194 (A*C u^j*propMatrix192 (R u) t) u.h u.x)
  have e : (∫ t in (0:ℝ)..1,‖f 0 t‖^2)<μ := by
    simp only [f,pow_zero,mul_one]
    refine (dissipation_bound204 u.p u.a u.s hn u.h u.x).trans_lt ?_
    have z : layerSize (propagateSlots (R u) 1 u.x-u.x)≤u.τ :=
      ((move201 u.p u.a u.s zero_le_one u.x).trans_eq (one_mul _)).trans u.null
    have z' := z.trans_lt v
    rw [lt_div_iff₀ (by positivity)] at z'
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (u.size.trans (by linarith : b≤b+1)) (layer_size_nonneg _)) z'
  have z := w _ f (face_deriv204 u.p u.a u.s u.h u.x)
    (face_bound204 u.p u.a u.s u.h u.x hx) e 0 ⟨le_rfl,by positivity⟩
  simpa only [f,A,prop_zero204,mul_one,pack_norm204] using z

theorem null_inward (hb : 0<b) (d r : ℕ) :
    SmallNull (fun u : W => mom204 (mask204 d)*C u^r) := by
  induction d generalizing r with
  | zero => exact null_zero hb r
  | succ d ih =>
    have q := (ih r).left (fun u => mom204 (mask204 d*H u)) (forwardCost ν 1^2)
      (fun u => (mom_norm204 _).trans (inside_norm204 u.p u.a u.s d))
    have t := (((ih (r+2)).add (null_zero hb (r+1))).add q).left
      (fun u => mom204 ((edge204 d (H u))ᵀ)) (forwardCost ν 1^2+forwardCost ν 1^2)
      (fun u => (mom_norm204 _).trans (by rw [transpose_norm192]; exact edge_norm204 u.p u.a u.s d))
    apply ((ih r).sub t).eq
    exact (null_n.eventually (eventually_gt_atTop (2*d+2))).mono fun u hn =>
      (step_band204 u.p u.a u.s hn r).symm

theorem null_momentum (hb : 0<b) (d : ℕ) :
    SmallNull (fun _ : W => mom204 (mask204 d)) := by
  simpa only [pow_zero,mul_one] using (null_inward (ν:=ν) hb d 0)

theorem null_energy (hb : 0<b) (d : ℕ) :
    SmallNull (fun u : W => low204 (mask204 d*R u)) := by
  have v := null_inward (ν:=ν) hb d 1
  simp only [pow_one] at v
  apply (v.add (null_momentum hb 0)).eq
  exact (null_n.eventually (eventually_gt_atTop 0)).mono fun u hn => first204 u.p u.a u.s hn d

theorem null_strip (p : 0<ν) (hb : 0<b) (d : ℕ) :
    SmallNull (fun _ : W => band204 d) := by
  rw [small_null_iff]
  intro δ hd
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (g:=1) zero_le_one)
  let c := forwardCost ν 1*b
  have hp : 0<c+1 := by unfold c; positivity
  let e := δ/2/(c+1)
  have ep : 0<e := by unfold e; positivity
  obtain ⟨_,Q,w⟩ := roots192 p ep
  let A := fun u : W => Polynomial.aeval (H u) Q
  have q := (null_energy (ν:=ν) hb (d+Q.natDegree)).left
    (fun u => up204 (mask204 d*A u)) (1/ν+e)
    (fun u => approx_norm204 u.p u.a u.s d (A u) (w u.n u.M u.a u.s).2.2.2)
  have v := (null_momentum hb d).add q
  filter_upwards [(small_null_iff _).mp v _ (half_pos hd)] with u h
  apply lt_of_le_of_lt (local_bound204 u.p u.a u.s (A:=A u) (w u.n u.M u.a u.s).2.1 d u.h u.x
    (w u.n u.M u.a u.s).2.2.2)
  rw [←add_halves δ]
  refine add_lt_add_of_lt_of_le h ?_
  calc
    _ ≤ e*forwardCost ν 1*b := mul_le_mul_of_nonneg_left u.size (by positivity)
    _ = e*c := mul_assoc ..
    _ ≤ e*(c+1) := mul_le_mul_of_nonneg_left (by linarith) ep.le
    _ = δ/2 := div_mul_cancel₀ _ hp.ne'

/-- **Face bands of an approximate null vector** (first claim of Lemma
le:fibre), for any number of legs and uniform in the board, the coupling,
the tensor and the marked leg: a bounded tensor with `|C x|≤τ`, `τ` small
and `n` large, is small in every face band of fixed width. -/
theorem band_null (p : 0<ν) (hb : 0<b) (d : ℕ) {δ : ℝ} (hd : 0<δ) :
    ∃ τ>0,∃ n₀ : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (k : ℕ)
      (h : Fin (k+1)) (x : ComplexSlots (SlabCoord (Site n M)) (k+1)),n₀≤n → layerSize x≤b →
      layerSize (harmonicAction (hartreeEnergyRoot n M p zero_le_one a s) x)≤τ →
        layerSize (leg194 (band204 d) h x)<δ := by
  have z := (small_null_iff _).mp (null_strip (b:=b) p hb d) δ hd
  rw [Filter.eventually_inf] at z
  obtain ⟨S,hS,T,hT,hST⟩ := z
  obtain ⟨A,hA,hAS⟩ := mem_comap.1 hS
  obtain ⟨B,hB,hBT⟩ := mem_comap.1 hT
  obtain ⟨n₀,hn₀⟩ := mem_atTop_sets.1 hA
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨r/2,by positivity,n₀,?_⟩
  intro n M nz ε a s k h x hn hx hc
  let u : NullBoard ν b := ⟨n,M,nz,ε,p,a,s,k,h,x,r/2,hx,hc⟩
  exact hST u ⟨hAS (hn₀ n hn),hBT (hr (by
    simp only [u,Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos r0)]; linarith))⟩

end
end SlabHeat3D.EulerSum
