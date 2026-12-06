import SlabHeat3D.Opposite44Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (hν : 0<ν) {e : ℕ → ℝ} (he : ∀ n,0≤e n) (hs : ∀ n,3*e n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
local notation "W" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))
variable (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun x : ℝ => (𝓕 g) x)) (hn : (∫ x,‖g x‖^2)=1)
variable (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0) {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1)
    {r : ∀ n,Fin (n+1)} (hr : Tendsto (fun n : ℕ => ((r n).val:ℝ)/n) atTop (𝓝 X))
local notation "D" => limitingNormalMass ν y z
local notation "v₀" => (fun n b => slabPacket (wrappedWindow g n) ((r n,p n,b),(k:WaveCircle)))
include scale hg hn hy hz hk hx hr

/-- Both waves start in the very same frame cell. Delete the countable
wall and integral-travel times for that cell before averaging. -/
theorem opposite44_point (swap : swaps44 F) (B : ℝ) :
    ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) B),
      Tendsto (fun n => overlapRead44 L R F (W n) (n*a) (wrappedWindow g n)
        ((r n,p n,s),(k:WaveCircle))) atTop (𝓝 0) := by
  obtain ⟨l,lp,f⟩ := slab_quantize_bound L
  obtain ⟨b,bp,h⟩ := slab_quantize_bound R
  filter_upwards [opposite44_separate (limit_mass_positive hν y z) hx hk s B,
    ae_restrict_mem measurableSet_Ioc] with a sep ha
  obtain ⟨u,v,ne⟩ := sep
  let x := rayPosition D X a (!s) k (endpointLeg D X (!s) k a)
  let y₀ := rayPosition D X a s k (endpointLeg D X s k a)
  have pos : 0 < |x-y₀| := abs_pos.mpr (sub_ne_zero.mpr ne.symm)
  let V := fun n => propagated44 L (W n) (n*a) (v₀ n (!s))
  let Z := fun n => propagated44 R (W n) (n*a) (v₀ n s)
  have t (n : ℕ) : 0≤(n:ℝ)*a := mul_nonneg (Nat.cast_nonneg _) ha.1.le
  have bound : ∀ᶠ n in atTop,cLength (V n)≤l ∧ cLength (Z n)≤b := by
    filter_upwards [wrapped_unit g hn] with n w
    have unit (i) : cLength (v₀ n i)=1 := by rw [cLength,packet_unit w,Real.sqrt_one]
    exact ⟨(propagated44_bound L hν (he n) (hs n) lp (t n) (f n (m n)) _).trans_eq
      (by rw [unit,mul_one]),(propagated44_bound R hν (he n) (hs n) bp (t n) (h n (m n)) _).trans_eq
      (by rw [unit,mul_one])⟩
  have close : Tendsto (fun n => overlap44 (V n) (Z n)) atTop (𝓝 0) := by
    have d := opposite44_flight L hν he hs scale g hg hn p hy hz (!s) hk hx hr ha.1.le _ v
    have e := opposite44_flight R hν he hs scale g hg hn p hy hz s hk hx hr ha.1.le _ u
    have w := ((d.mul_const b).add (e.const_mul l)).div_const |x-y₀|
    rw [zero_mul,mul_zero,add_zero,zero_div] at w
    refine squeeze_zero' (Eventually.of_forall fun _ => overlap44_nonneg _ _) ?_ w
    filter_upwards [bound] with n q
    rw [le_div_iff₀ pos,mul_comm]
    exact (overlap44_distance (V n) (Z n) x y₀).trans
      (add_le_add (mul_le_mul_of_nonneg_left q.2 (coeff_nonneg _))
        (mul_le_mul_of_nonneg_right q.1 (coeff_nonneg _)))
  let c := flipFactor44 F (X,(k:WaveCircle),y,z) s
  have e := flip44_limit F swap g hn hx hr hy hz s (k:WaveCircle)
  have w := ((e.const_mul l).mul_const b).add (close.const_mul ‖c‖)
  rw [mul_zero,zero_mul,mul_zero,add_zero] at w
  refine squeeze_zero' (Eventually.of_forall fun _ => overlap44_nonneg _ _) ?_ w
  filter_upwards [bound] with n q
  have d := propagated44_error L hν (he n) (hs n) lp (t n) (f n (m n))
    (modeRead44 F (v₀ n s)) (v₀ n (!s)) c
  exact (overlap44_replace _ (V n) (Z n) c).trans
    (add_le_add (mul_le_mul d q.2 (coeff_nonneg _) ((coeff_nonneg _).trans d)) le_rfl)

end
end SlabHeat3D.EulerSum
