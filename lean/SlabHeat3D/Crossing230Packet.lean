import SlabHeat3D.Crossing230Outside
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
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))

variable (hT : 0<T) (L : ℕ) (gap : rayGap (limitingNormalMass ν y z) X T s k L ∈ Set.Ioo (0:ℝ) 1)
    {ρ : ℝ} (hw : ImpactWindows (limitingNormalMass ν y z) X T s k L ρ)
    {t : ℕ → ℝ} (time : Tendsto (fun n => t n/n) atTop (𝓝 T))
include scale hy hz hg hk hx hb hT gap time

/-- As in (50), with the stop in a fixed gap. There is no tail of
future reflections in the R25 covariance. The time divided by n is
allowed to move, in particular for the original τ/ε². -/
theorem bracket_packet230 (hg1 : (∫ u,‖g u‖^2)=1) :
    Tendsto (fun n => cLength ((fun i => ∑ j,bracket230 (U n) (t n) i j*x n j)-
      (∑ i ∈ Finset.range L,impactTerm D X ℓ k 0 1 s i) • x n)) atTop (𝓝 0) := by
  have hd : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' (flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz)
      (fun i => (physical_background_interval (n:=i) hν (he i) le_rfl (hs i) (p i)).1))
  obtain ⟨r,hr⟩ := (small_impact_windows hd hk hx gap).exists
  have out := outside230 hν he hs scale p hy hz g hg s hk hx hb hT L gap hr time
  let f := impactTerm D X ℓ k 0 1 s
  let b' := fun i n => signedRead (U n) (x n) 0 (impactInterval n (τ i) r)
  have lim (i : ℕ) (hi : i ∈ Finset.range L) :
      Tendsto (fun n => cLength (b' i n-f i • x n)) atTop (𝓝 0) := by
    obtain ⟨e,l,a⟩ := physical_impact_term hν he hs scale p hy hz g hg s hk hx hb hT.le
      L gap hr hg1 0 1 i (mem_range.mp hi)
    simp only [zero_div,abs_zero,zero_mul] at l a
    exact squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) a l
  have hits := tendsto_finset_sum (Finset.range L) lim
  have w := out.add hits
  simp only [sum_const_zero,add_zero] at w
  have win : ∀ᶠ n in atTop, ImpactWindows D X (t n/n) s k L r := by
    have v : Tendsto (fun n => 1-rayGap D X (t n/n) s k L) atTop
        (𝓝 (1-rayGap D X T s k L)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.sub (time.const_mul _)))
    filter_upwards [v.eventually_const_lt hr.last] with n l
    exact ⟨hr.speed,hr.width,hr.first,hr.apart,l⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) ?_ w
  filter_upwards [eventually_gt_atTop 0,win,time.eventually_const_lt hT] with n hn hw' ht
  have eq := bracket_partition230 hν (he n) (hs n) hw' ht.le hn (x n)
  rw [div_mul_cancel₀ _ (show (n:ℝ)≠0 by positivity)] at eq
  rw [eq,add_sub_assoc,Finset.sum_smul,←sum_sub_distrib]
  refine (coeff_add _ _).trans (add_le_add le_rfl ?_)
  simp only [coeff_length,WithLp.toLp_sum]
  exact norm_sum_le _ _

end
end SlabHeat3D
