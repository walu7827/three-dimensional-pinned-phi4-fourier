import SlabHeat3D.ImpactSymbolBound
import SlabHeat3D.StoppedFrequency
import SlabHeat3D.PhysicalFacePropagation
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
variable {ν ℓ X : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
local notation "v" => (fun n => flightInput (P n) (p n))
variable (hg1 : (∫ u,‖g u‖^2)=1)
include scale hy hz hg hk hx hb hg1

/-- R13 after (113). In (50) the actual frequency is η/n and the
limiting phase at the j-th hit is exp(i η d_j/ℓ). -/
theorem source_face_packet (hl : 0<ℓ) (η : ℝ) :
    Tendsto (fun n => cLength ((fun i => ∑ j,faceHessian (U n) (η/n) i j*v n j)-
      impactSymbol D X ℓ k η ℓ s • v n)) atTop (𝓝 0) := by
  let ξ := fun n : ℕ => η*ε n^2/ℓ
  have freq : Tendsto (fun n : ℕ => |η/n-ξ n| * (n:ℝ)) atTop (𝓝 0) := by
    have a := ((scale.const_mul η).div_const ℓ).const_sub η
    rw [mul_div_cancel_right₀ _ hl.ne',sub_self] at a
    have t := a.abs
    rw [abs_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show η-η*((n:ℝ)*ε n^2)/ℓ=(η/n-ξ n)*n by
      unfold ξ
      rw [sub_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0)]
      ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  have len : Tendsto (fun n => cLength (v n)) atTop (𝓝 1) := by
    simp_rw [flight_input_length]
    exact open_packet_length g hg1 hx (packet_center_ratio hb)
  have old := physical_face_packet_limit hν he hs scale p hy hz g hg s hk hx hb hg1 η ℓ
  have hd := limit_mass_positive hν y z
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one (wall_reflectivity_nonneg D k)
    (wall_reflectivity_lt_one hd hk)).sqrt
  rw [Real.sqrt_zero] at tail
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (coeff_nonneg _),?_⟩
  intro δ hδ
  obtain ⟨j,small,hj⟩ := ((tail.eventually_lt_const hδ).and (eventually_gt_atTop 0)).exists
  obtain ⟨T,hT,gap⟩ := impact_stop_exists hd hx hk s hj
  have surv := (physical_forward_mass (t:=fun n => T*n) hν he hs scale p hy hz g hg s hk hx hb
    (fixed_ray_time T) (Eventually.of_forall fun n => mul_nonneg hT (Nat.cast_nonneg n))
    j gap hg1).sqrt
  have t := ((((freq.mul_const T).mul len).add surv).add old)
  rw [zero_mul,zero_mul,zero_add,add_zero] at t
  filter_upwards [t.eventually_lt_const small] with n hn
  let w := fun i => ∑ j,faceHessian (U n) (ξ n) i j*v n j
  rw [show ∀ a b : SlabCoord (Site n (m n)) → ℂ,a-b=(a-w)+(w-b) from fun _ _ => by abel]
  refine lt_of_le_of_lt ((coeff_add _ _).trans (add_le_add ?_ le_rfl)) hn
  have e := stopped_frequency hν (he n) (hs n) (v n) (η/n) (ξ n)
    (mul_nonneg hT (Nat.cast_nonneg n))
  rw [show |η/n-ξ n| * (T*n)=|η/n-ξ n| * n*T by ring] at e
  exact e

end
end SlabHeat3D
