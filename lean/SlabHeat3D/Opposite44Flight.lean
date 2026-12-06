import SlabHeat3D.Opposite44Local
import SlabHeat3D.Opposite44Geometry
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]

variable {ι : Type} [Fintype ι] (L : ι → SlabMode)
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

/-- R11 (96). A fixed finite translation of the actual evolved frame
packet remains concentrated at its folded endpoint. Keep the full
reflected amplitude, including the case of a vanishing amplitude. -/
theorem opposite44_flight {a : ℝ} (ha : 0≤a) (j : ℕ)
    (gap : rayGap D X a s k j ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => cLength (distance44 (rayPosition D X a s k j)
      (modeRead44 L (slabEvolution (W n) (n*a) (v₀ n s))))) atTop (𝓝 0) := by
  let b := fun n => ((r n).val:ℝ)
  let t := fun n : ℕ => (n:ℝ)*a
  have ht : Tendsto (fun n : ℕ => t n/n) atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n h
    unfold t
    field_simp
  have hf : ∀ᶠ n in atTop,0≤t n :=
    Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) ha
  let T := centeredMode44 (rayPosition D X a s k j) ∘ L
  obtain ⟨C,_,c⟩ := slab_quantize_bound T
  have bound : ∀ᶠ n in atTop,∀ u,cLength (fun i => ∑ l,slabQuantize (n:=n) (M:=m n) T i l*u l)
      ≤C*cLength u := Eventually.of_forall fun n => c n (m n)
  have center := physical_return_center hν he hs scale p hy hz g s (b:=b) hr ht hf j gap
  have atEnd := opposite44_center L (returnEnvelope j g) (return_envelope_unit j hn)
    (ray_position_interior gap) center hy hz s ((-1)^j*k)
  have w := (physical_leg_weight (b:=b) (t:=t) hν he hs scale p hy hz g s hk j).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _)] at w
  have u := w.mul atEnd
  rw [mul_zero] at u
  have img := physical_forward_image hν he hs scale p hy hz g hg s hk hx (b:=b) hr ht hf j gap
  have out := (residual_close bound 0 img).mpr (by
    simp_rw [reflected_centre,residual_scale,coeff_smul]
    exact u)
  have close := frame_initial_limit g hn hx hr p s k
  have moved : Tendsto (fun n => cLength (slabEvolution (W n) (t n) (v₀ n s)-
      slabEvolution (W n) (t n) (fourier (r n).val (k:WaveCircle) •
        initialSlabPacket g (r n) (p n) s k))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ close
    filter_upwards [hf] with n h
    rw [←slab_evolution_sub]
    exact slab_evolution_contract hν (he n) (hs n) h _
  simp_rw [←centeredMode44_read]
  refine (residual_close bound 0 moved).mpr ?_
  simp_rw [slab_evolution_smul,residual_scale,coeff_smul,
    show ∀ i : ℤ,‖fourier i (k:WaveCircle)‖=1 from fun _ => Circle.norm_coe _,one_mul]
  simp only [flightInput,slabFlight] at out
  exact out

end
end SlabHeat3D.EulerSum
