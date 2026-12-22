import SlabHeat3D.FaceBandHS
import SlabHeat3D.Bulk205Kernel

/-! # M3, Lemma le:fibre: from the open drift to the bare periodic one

Paper (proof of Lemma le:fibre): "Inside, `H_*`, `H_*^{±1/2}` are replaced
by the bare periodic functions, up to an operator error and an error
supported in a face band"; the band part is small on `Y` by the first
claim. Hence `‖(J₁+J₂)u‖=o(1)`, where `J` is the frictionless rotation
of the periodic board.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false

section board
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

theorem scaled_leg (A : Matrix J J ℝ) (i : Fin 2) (Y : Matrix J J ℝ) :
    leg194 A i ((Real.sqrt (slabVolume n M):ℂ) • pairSlots Y)=
      (Real.sqrt (slabVolume n M):ℂ) • leg194 A i (pairSlots Y) := by
  funext v; simp only [leg194,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem layer_left (A Y : Matrix J J ℝ) :
    layerSize (leg194 A 0 ((Real.sqrt (slabVolume n M):ℂ) • pairSlots Y))=hsN (A*Y) := by
  rw [scaled_leg,pair_leg_zero,pair_layer]

theorem layer_right (A Y : Matrix J J ℝ) :
    layerSize (leg194 A 1 ((Real.sqrt (slabVolume n M):ℂ) • pairSlots Y))=hsN (Y*Aᵀ) := by
  rw [scaled_leg,pair_leg_one,pair_layer]

omit [NeZero M] in
theorem band_symm (d : ℕ) : (band204 d : Matrix J J ℝ)ᵀ=band204 d := by
  rw [band_matrix205]; exact diagonal_transpose _

end board

variable {ν R b : ℝ}
local notation "S" => Sample205 ν R
local notation "L" => comap (fun u : S => u.ε) (𝓝 0)
local notation "dₚ" => fun u : S => @phaseDepth205 u.n u.M
local notation "Uₑ" => fun u : S => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s

/-- Every matched open/periodic one-leg operator agrees, in HS norm, on
both legs of an approximate null quadratic. The thresholds do not depend
on the board or on the time in `[0,R]`. -/
theorem transfer_null (p : 0<ν)
    {A F : ∀ u : S,Matrix (SlabCoord (Site u.n u.M)) (SlabCoord (Site u.n u.M)) ℝ}
    (q : Approx205 L dₚ dₚ A F) (hb : 0<b) {δ : ℝ} (hδ : 0<δ) :
    ∃ τ>0,∃ e>0,∃ n₀ : ℕ,∀ (u : S) (Y : Matrix (SlabCoord (Site u.n u.M)) (SlabCoord (Site u.n u.M)) ℝ),
      n₀≤u.n → u.ε≤e → hsN Y≤b → hsN (twoLeg (Uₑ u) Y)≤τ →
        hsN ((A u-F u)*Y)<δ ∧ hsN (Y*(A u-F u)ᵀ)<δ := by
  obtain ⟨C,cp,v⟩ := q.bound
  have c : Continuous (fun e : ℝ => (e+e)*b+(C+e+(C+e))*e) := by fun_prop
  have small := c.continuousAt.eventually
    (gt_mem_nhds (show (0+0)*b+(C+0+(C+0))*0<δ by simpa using hδ))
  obtain ⟨e,ep,budget⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and
    (small.filter_mono nhdsWithin_le_nhds)).exists
  change 0<e at ep
  obtain ⟨d,w⟩ := q.approx e ep
  obtain ⟨r,rp,g⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp (v.and w))
  obtain ⟨τ,τ0,n₀,h⟩ := band_null_hs p hb d ep
  refine ⟨τ,τ0,r/2,by positivity,n₀,?_⟩
  intro u Y hn he hY hC
  have near : dist u.ε 0<r := by
    rw [Real.dist_0_eq_abs,abs_of_nonneg u.a]; linarith
  obtain ⟨⟨c₁,c₂⟩,X,Z,m,f,j⟩ := g near u rfl
  obtain ⟨z₀,z₁⟩ := h u.n u.M u.a u.s Y hn hY hC
  have k (i : Fin 2) := cut205 (k:=1) m c₁ c₂ f j i ((Real.sqrt (slabVolume u.n u.M):ℂ) • pairSlots Y)
  have k₀ := k 0
  have k₁ := k 1
  rw [layer_left,layer_left,pair_layer] at k₀
  rw [layer_right,layer_right,pair_layer,band_symm] at k₁
  have fin {x : ℝ} (hx : x<e) : (e+e)*hsN Y+(C+e+(C+e))*x<δ :=
    (add_le_add (mul_le_mul_of_nonneg_left hY (by positivity))
      (mul_le_mul_of_nonneg_left hx.le (by positivity))).trans_lt budget
  exact ⟨k₀.trans_lt (fin z₀),k₁.trans_lt (fin z₁)⟩

/-- **`‖(J₁+J₂)u‖=o(1)`** (Lemma le:fibre): an approximate null quadratic
of the open damped board is an approximate null quadratic of the bare
periodic frictionless rotation. -/
theorem spin_null (p : 0<ν) (hb : 0<b) {δ : ℝ} (hδ : 0<δ) :
    ∃ τ>0,∃ e>0,∃ n₀ : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
      n₀≤n → ε≤e → hsN Y≤b → hsN (twoLeg (hartreeEnergyRoot n M p zero_le_one a s) Y)≤τ →
        hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)<δ := by
  obtain ⟨τ,τ0,e,e0,n₀,h⟩ := transfer_null (R:=0) p (drift_approx205 (ν:=ν) (R:=0)) hb
    (by positivity : 0<δ/3)
  refine ⟨min τ (δ/3),lt_min τ0 (by positivity),e,e0,n₀,?_⟩
  intro n M _ ε a s Y hn he hY hC
  obtain ⟨x,y⟩ := h ⟨n,M,inferInstance,ε,p,a,s,0,⟨le_rfl,le_rfl⟩⟩ Y hn he hY (hC.trans (min_le_left _ _))
  dsimp only at x y
  have eq : (bareSpin ν)ᵀ*Y+Y*bareSpin ν=twoLeg (hartreeEnergyRoot n M p zero_le_one a s) Y-
      (((energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ-(bareSpin ν)ᵀ)*Y+
      Y*((energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ-(bareSpin ν)ᵀ)ᵀ) := by
    rw [twoLeg,transpose_sub,transpose_transpose,transpose_transpose,sub_mul,mul_sub]; abel
  rw [eq]
  refine (hsN_sub _ _).trans_lt ?_
  linarith [hsN_add (((energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ-(bareSpin ν)ᵀ)*Y)
    (Y*((energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ-(bareSpin ν)ᵀ)ᵀ),
    hC.trans (min_le_right _ _)]

end
end SlabHeat3D.EulerSum
