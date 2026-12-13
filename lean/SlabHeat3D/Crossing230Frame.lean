import SlabHeat3D.Crossing230Reversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ∀ n,Fin (n+1)} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => ((b n).val:ℝ)/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z

include scale hy hz hg hk hx hb
/-- R25 (230) on the actual periodic frame of (51). The sign change
in the normal velocity is exactly the reversal in the free solution.
The stopping time is the original kinetic time, not a rounded one. -/
theorem covariance_packet230 (hg1 : (∫ u,‖g u‖^2)=1) (hl : 0<ℓ)
    {r : ℝ} (hr : 0<r) (L : ℕ) (gap : rayGap D X (r/ℓ) (!s) k L ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => cLength (packetResidual (covariance230 (U n) (r/ε n^2))
      (zeroCollisionStep ν ℓ (ℓ*X) r
        (if s then ((k:WaveCircle),y,z) else reflectNormal ((k:WaveCircle),y,z)))
      (slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle))))) atTop (𝓝 0) := by
  have c : Tendsto (fun n : ℕ => (r/ε n^2)/n) atTop (𝓝 (r/ℓ)) := by
    refine (tendsto_const_nhds.div scale hl.ne').congr ?_
    intro n
    simp only [Pi.div_apply]
    ring
  have e : zeroCollisionStep ν ℓ (ℓ*X) r
      (if s then ((k:WaveCircle),y,z) else reflectNormal ((k:WaveCircle),y,z)) =
      ∑ i ∈ Finset.range L,impactTerm D X ℓ k 0 1 (!s) i := by
    have v := count230 (limit_mass_positive hν y z) hk hl gap
    rw [mul_div_cancel₀ _ hl.ne'] at v
    rw [zeroCollisionStep,mul_div_cancel_left₀ _ hl.ne',←v]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false,
      face_read_reverse,face_read_ray,if_neg hk]
  simp only [covariance_turn230,e]
  apply face_packet_transfer g hg1 hx hb (!s) k _ (Eventually.of_forall
    fun n => bracket_bound230 hν (he n) (hs n) (r/ε n^2))
  have eq (n : ℕ) : initialSlabPacket g (b n) (p n) (!s) k =
      flightInput (slabFlight (n:=n) hν (he n) (hs n) (p n) (!s) k (b n).val g) (p n) := by
    simp only [initialSlabPacket,flightInput,slabFlight,Complex.ofReal_natCast]
  simp_rw [eq]
  exact bracket_packet230 hν he hs scale p hy hz g hg (!s) hk hx hb (div_pos hr hl) L gap c hg1

end
end SlabHeat3D
