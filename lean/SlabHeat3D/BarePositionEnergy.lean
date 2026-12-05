import SlabHeat3D.BareStrongRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

def bareJointDiagonal (ν L : ℝ) (f : Fn) (x : PacketPoint) := bareTimeDiagonal ν L f x.1 x.2

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

theorem bare_joint_mem {a : ℕ → Fn} {f : Fn} (h : RayEntryLimit a f) : MemLp f 2 μ := by
  obtain ⟨C,_,b⟩ := h.bound
  refine MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (h.cont n).aestronglyMeasurable) h.limit) C ?_
  filter_upwards [ray_cell_frame,h.limit] with x hx t
  exact le_of_tendsto' t.norm (fun n => b n x hx)

theorem bare_position_energy {f : Fn} (u : MemLp f 2 μ) :
    ‖u.toLp _‖^2=∫ X,∫ k,‖f (X,k)‖^2 ∂waveLaw ∂cellLaw := by
  rw [←integral_prod (fun x => ‖f x‖^2)
    ((memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u),
    ←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.coeFn_toLp] with x e
  rw [e,real_inner_self_eq_norm_sq]

/-- Integrate the two slice errors against the same dX. No measurable
choice of representatives for the wave operator is needed here. -/
theorem bare_position_difference (p : 0<ν) {C R : ℝ} (cp : 0<C) (l : 0≤L) (r : 0≤R)
    {f : Fn} (u : MemLp f 2 μ) (d : MemLp (D ν L f) 2 μ) (e : MemLp (D ν R f) 2 μ)
    (a : BareStrongRead ν p C L f) (b : BareStrongRead ν p C R f) :
    ‖d.toLp _-e.toLp _‖≤(C*(1+L)^(-(1:ℝ)/6)+C*(1+R)^(-(1:ℝ)/6))*‖u.toLp _‖ := by
  let K := C*(1+L)^(-(1:ℝ)/6)+C*(1+R)^(-(1:ℝ)/6)
  change _≤K*_
  have kp : 0≤K := by unfold K; positivity
  apply le_of_sq_le_sq _ (mul_nonneg kp (norm_nonneg _))
  rw [←MemLp.toLp_sub d e,mul_pow,bare_position_energy,bare_position_energy,←integral_const_mul]
  have i := (memLp_two_iff_integrable_sq_norm (d.sub e).aestronglyMeasurable).mp (d.sub e)
  have j := (memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u
  apply integral_mono_ae i.integral_prod_left (j.integral_prod_left.const_mul _)
  unfold BareStrongRead at a b
  filter_upwards [a,b] with X A B
  obtain ⟨v,g,h⟩ := A
  obtain ⟨_,w,t⟩ := B
  change (∫ k,‖(bareTimeDiagonal ν L f X-bareTimeDiagonal ν R f X) k‖^2 ∂waveLaw) ≤
    K^2*(∫ k,‖f (X,k)‖^2 ∂waveLaw)
  rw [←wave_norm_square (g.sub w),MemLp.toLp_sub g w,←wave_norm_square v,←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  let y := bareCollisionOperator ν p (v.toLp _)
  rw [←add_sub_add_right_eq_sub _ _ y]
  exact (norm_sub_le _ _).trans ((add_le_add h t).trans_eq (add_mul _ _ _).symm)

end
end SlabHeat3D
