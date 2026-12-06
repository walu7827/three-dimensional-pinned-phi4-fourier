import SlabHeat3D.ImpactMajorant
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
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
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))
local notation "R" => wallReflectivity D k
variable (hg1 : (∫ u,‖g u‖^2)=1)
include scale hy hz hg hk hx hb hg1

/-- R6 (50), in the original energy coordinates and with the signed
symbol (45). The stopping count and the widths are chosen on this ray.
The majorant first takes the board limit for fixed count and width. -/
theorem physical_face_packet_limit (l q : ℝ) :
    Tendsto (fun n => cLength ((fun i => ∑ j,faceHessian (U n) (l*ε n^2/q) i j*x n j)-
      impactSymbol D X ℓ k l q s • x n)) atTop (𝓝 0) := by
  have hd : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' (flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz)
      (fun i => (physical_background_interval (n:=i) hν (he i) le_rfl (hs i) (p i)).1))
  let C := fun J => ‖(∑ i ∈ Finset.range J,impactTerm D X ℓ k l q s i)-impactSymbol D X ℓ k l q s‖
  have scalar : Tendsto C atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((impact_partial_limit hd hk X ℓ l q s).sub_const (impactSymbol D X ℓ k l q s)).norm
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one (wall_reflectivity_nonneg D k)
    (wall_reflectivity_lt_one hd hk)).sqrt.const_mul (1/2)
  rw [Real.sqrt_zero,mul_zero] at tail
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (coeff_nonneg _),?_⟩
  intro δ hδ
  have small := (tail.add scalar).eventually (gt_mem_nhds (by simpa using hδ : (0:ℝ)+0<δ))
  obtain ⟨J,hJ,hj⟩ := (small.and (eventually_gt_atTop 0)).exists
  obtain ⟨T,hT,gap⟩ := impact_stop_exists hd hx hk s hj
  have width : Tendsto (fun ρ : ℝ => (J:ℝ)*(|l/q| *(|ℓ| *ρ))+(1/2)*Real.sqrt (R^J)+C J)
      (𝓝[>] 0) (𝓝 ((1/2)*Real.sqrt (R^J)+C J)) := by
    have a : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq,mul_zero,zero_add] using
      (((((a.const_mul |ℓ|).const_mul |l/q|).const_mul (J:ℝ)).add_const
        ((1/2)*Real.sqrt (R^J))).add_const (C J))
  obtain ⟨ρ,hw,hr⟩ := ((small_impact_windows hd hk hx gap).and
    (width.eventually (gt_mem_nhds hJ))).exists
  obtain ⟨e,u,v⟩ := physical_impact_majorant hν he hs scale p hy hz g hg s hk hx hb hT J gap hw hg1 l q
  exact (v.and (u.eventually (gt_mem_nhds hr))).mono fun _ h => h.1.trans_lt h.2

end
end SlabHeat3D
