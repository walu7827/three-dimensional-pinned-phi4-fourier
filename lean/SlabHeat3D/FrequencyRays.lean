import SlabHeat3D.TrueForceRays
import SlabHeat3D.BulkRegularity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "Fn" => PacketPoint → ℂ

theorem frequency_regular : ∀ᵐ x ∂μ,x ∈ bulkRegular := by
  rw [←frame_point_law.map_eq,ae_map_iff (p:=fun x => x ∈ bulkRegular)
    frame_point_law.measurable.aemeasurable bulk_regular_open.measurableSet]
  exact bulk_regular_ae

/-- At a fixed nongrazing ray the impact series has the same summable
majorant for every frequency, including zero. -/
theorem face_frequency_cont (p : 0<ν) (ℓ : ℝ) {x : PacketPoint} (hx : x ∈ bulkRegular) :
    Continuous (fun η => faceImpactSymbol ν ℓ η ℓ x true) := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
  subst w
  have hk := hx.2
  have a := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at a
  change (fourier 1 (k:WaveCircle)).im≠0 at hk
  rw [a,Complex.exp_ofReal_mul_I_im] at hk
  simp_rw [face_impact_symbol_ray _ _ _ _ _ hk,impactSymbol]
  let d := limitingNormalMass ν y z
  have hd := limit_mass_positive p y z
  have g := (hasSum_geometric_of_lt_one (wall_reflectivity_nonneg d k)
    (wall_reflectivity_lt_one hd hk)).mul_left ((1-wallReflectivity d k)/2)
  refine continuous_tsum (fun i => ?_) g.summable (fun i η =>
    (impact_term_norm hd hk X ℓ η ℓ true i).le)
  unfold impactTerm impactFactor portPhase
  fun_prop

theorem packet_frequency_cont (p : 0<ν) (B : ℝ) (f : C(PacketPoint,ℂ))
    {x : PacketPoint} (hx : x ∈ bulkRegular) :
    Continuous (fun η => reflectedBulkSymbol ν B η f x) := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
  subst w
  have hk := hx.2
  have a := normal_carrier (n:=1) (Fin.last 1) k
  simp only [Fin.val_last,Nat.cast_one,one_mul] at a
  change (fourier 1 (k:WaveCircle)).im≠0 at hk
  rw [a,Complex.exp_ofReal_mul_I_im] at hk
  have eq (η : ℝ) : reflectedBulkSymbol ν B η f (X,(k:WaveCircle),y,z)=
      endpointFourier ν B η f X k y z true :=
    reflected_bulk_branch ν B η f X k y z true
  simp_rw [eq,endpointFourier]
  obtain ⟨K,b⟩ := endpoint_signal_bound f.continuous p hx.1 hk y z true
  refine continuous_of_dominated (fun η => ((phase_cont η).measurable.mul
    (endpoint_signal_measurable f.continuous ν X k y z true)).aestronglyMeasurable)
    (fun η => ?_) (integrable_const K) (ae_of_all _ fun t => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul,port_phase_unit,one_mul]
    exact b t ht.1.le
  · unfold portPhase
    fun_prop

end
end SlabHeat3D
