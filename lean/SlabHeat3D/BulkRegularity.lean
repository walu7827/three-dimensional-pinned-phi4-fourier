import SlabHeat3D.EndpointContinuity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- Only the interior nongrazing set is used for pointwise comparison.
The representative outside this open set never affects a frame integral. -/
def bulkRegular : Set PacketPoint :=
  {x | x.1 ∈ Ioo (0:ℝ) 1 ∧ (fourier 1 x.2.1).im≠0}

theorem bulk_regular_open : IsOpen bulkRegular := by
  have c : Continuous (fun x : PacketPoint => (fourier 1 x.2.1).im) := by fun_prop
  exact (isOpen_Ioo.preimage continuous_fst).inter (isOpen_ne_fun c continuous_const)

theorem bulk_regular_ae : ∀ᵐ q ∂frameLaw,framePoint q ∈ bulkRegular := by
  filter_upwards [frame_interior,frame_nongrazing] with q h v
  obtain ⟨k,e,hk⟩ := v
  refine ⟨h.1,?_⟩
  have a := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at a
  change (fourier 1 q.1).im≠0
  rw [←e,a,Complex.exp_ofReal_mul_I_im]
  exact hk

private def normalAngleAt (x : PacketPoint) : ℝ := (AddCircle.equivIco (2*π) 0 x.2.1).val

private theorem angle_value (x : PacketPoint) : (normalAngleAt x:WaveCircle)=x.2.1 :=
  (AddCircle.equivIco (2*π) 0).symm_apply_apply _

private theorem normal_chart {x : PacketPoint} (h : x ∈ bulkRegular) :
    ContinuousAt normalAngleAt x ∧ Real.sin (normalAngleAt x)≠0 := by
  have nz : x.2.1≠((0:ℝ):WaveCircle) := by
    intro e
    apply h.2
    rw [e,AddCircle.coe_zero,fourier_one]
    simp
  refine ⟨continuous_subtype_val.continuousAt.comp
    ((AddCircle.continuousAt_equivIco _ _ nz).comp (f:=fun y : PacketPoint => y.2.1)
      continuous_snd.fst.continuousAt),?_⟩
  have t := normal_carrier (n:=1) (Fin.last 1) (normalAngleAt x)
  simp only [Fin.val_last,Nat.cast_one,one_mul,angle_value] at t
  have u := h.2
  rw [t,Complex.exp_ofReal_mul_I_im] at u
  exact u

private theorem branch_chart (ν B η : ℝ) (f : PacketPoint → ℂ) (x : PacketPoint) (s : Bool) :
    branchAmplitude (reflectedBulkSymbol ν B η f) x s=
      endpointFourier ν B η f x.1 (normalAngleAt x) x.2.2.1 x.2.2.2 s := by
  have h := reflected_bulk_branch ν B η f x.1 (normalAngleAt x) x.2.2.1 x.2.2.2 s
  rw [angle_value] at h
  exact h

variable {ν B : ℝ} (hν : 0<ν) (η : ℝ) {f : PacketPoint → ℂ} {x : PacketPoint}
include hν

theorem bulk_branch_bound (hb : 0≤B) (hx : x ∈ bulkRegular) (s : Bool) {C : ℝ}
    (b : ∀ y : PacketPoint,y.1 ∈ Icc (0:ℝ) 1 → ‖f y‖≤C) :
    ‖branchAmplitude (reflectedBulkSymbol ν B η f) x s‖≤B*C := by
  rw [branch_chart]
  exact endpoint_integral_bound hν hx.1 (normal_chart hx).2 _ _ _ η hb
    (fun y hy => b y (Ioo_subset_Icc_self hy))

theorem bulk_branch_cont (B : ℝ) (c : Continuous f) (hx : x ∈ bulkRegular) (s : Bool) :
    ContinuousAt (fun y => branchAmplitude (reflectedBulkSymbol ν B η f) y s) x := by
  obtain ⟨C,b⟩ := packet_symbol_bounded c
  obtain ⟨k,hk⟩ := normal_chart hx
  simp_rw [branch_chart,endpointFourier]
  apply continuousAt_of_dominated (bound:=fun _ => C) _ _ (integrable_const _)
  · filter_upwards [endpoint_gap_ae (limit_mass_positive hν x.2.2.1 x.2.2.2) hk hx.1 s B]
      with a gap
    exact continuousAt_const.mul (endpoint_signal_cont_at hν k hk c s a gap)
  · exact Eventually.of_forall fun _ => ((phase_cont η).measurable.mul
      (endpoint_signal_measurable c _ _ _ _ _ _)).aestronglyMeasurable
  · filter_upwards [bulk_regular_open.mem_nhds hx] with y hy
    exact endpoint_phase_bound hν hy.1 (normal_chart hy).2 _ _ s η B
      (fun z hz => b z (Ioo_subset_Icc_self hz))

end
end SlabHeat3D
