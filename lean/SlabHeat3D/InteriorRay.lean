import SlabHeat3D.ImageGap
import SlabHeat3D.FrozenFlight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- A sequence of observation times strictly between hits in the limit.
At time zero this includes interior initial centres with j=0. -/
structure InteriorRay (d b t : ℕ → ℝ) (s : Bool) (k : ℝ) (j : ℕ) (D X T : ℝ) : Prop where
  pos : 0<D
  mass : Tendsto d atTop (𝓝 D)
  center : Tendsto (fun n => b n/n) atTop (𝓝 X)
  time : Tendsto (fun n => t n/n) atTop (𝓝 T)
  forward : ∀ᶠ n in atTop,0≤t n
  gap : rayGap D X T s k j ∈ Set.Ioo (0:ℝ) 1

variable {d b t : ℕ → ℝ} {s : Bool} {k D X T : ℝ} {j : ℕ}
    (h : InteriorRay d b t s k j D X T)

theorem ray_gap_limit (hd : 0<D) (a : Tendsto d atTop (𝓝 D))
    (u : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (v : Tendsto (fun n => t n/n) atTop (𝓝 T)) (s : Bool) (k : ℝ) (j : ℕ) :
    Tendsto (fun n => rayGap (d n) (b n/n) (t n/n) s k j) atTop (𝓝 (rayGap D X T s k j)) := by
  have f : Continuous (firstSpan (firstWall s k)) := by
    cases firstWall s k <;> unfold firstSpan <;>
      simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have c : ContinuousAt (fun z => normalTravel z k) D := by
    have q : ContinuousAt (fun z => bandFrequency z k) D := by unfold bandFrequency; fun_prop
    exact continuousAt_const.div q (band_frequency_pos hd k).ne'
  exact (((f.tendsto X).comp u).add_const (j:ℝ)).sub (((c.tendsto.comp a).mul v))

include h in
theorem InteriorRay.bounds :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n : ℕ in atTop,0<n ∧ d n ∈ Set.Icc (D/2) (D+1) ∧
      t n ∈ Set.Icc 0 ((|T|+1)*n) ∧
      rayGap (d n) (b n/n) (t n/n) s k j ∈ Set.Icc δ (1-δ) := by
  have e := ray_gap_limit h.pos h.mass h.center h.time s k j
  obtain ⟨δ,hδ,a⟩ := exists_between (lt_min h.gap.1 (sub_pos.mpr h.gap.2))
  have z := lt_min_iff.mp a
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop 0,h.mass.eventually (Icc_mem_nhds
    (half_lt_self h.pos) (lt_add_of_pos_right D zero_lt_one)),h.forward,
    h.time.eventually (gt_mem_nhds (show T < |T|+1 by linarith [le_abs_self T])),
    e.eventually (Icc_mem_nhds z.1 (by linarith [z.2] : rayGap D X T s k j<1-δ))]
    with n hn hd ht hu hg
  exact ⟨hn,hd,⟨ht,(div_le_iff₀ (by positivity : (0:ℝ)<n)).mp (le_of_lt hu)⟩,hg⟩

include h in
theorem InteriorRay.center_limit (g : 𝓢(ℝ,ℂ)) :
    Tendsto (fun n => flightCenter (n:=n) ⟨d n,s,k,b n,g⟩ j (t n)/n) atTop
      (𝓝 (firstSpan (imageWall (firstWall s k) j) (rayGap D X T s k j))) := by
  let w := imageWall (firstWall s k) j
  have c : Continuous (firstSpan w) := by
    cases w <;> unfold firstSpan <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  apply ((c.tendsto _).comp (ray_gap_limit h.pos h.mass h.center h.time s k j)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let P : FlightData n := ⟨d n,s,k,b n,g⟩
  change firstSpan w (rayGap P.d (P.b/n) (t n/n) P.s P.k j)=flightCenter P j (t n)/n
  rw [←scaled_image_gap P hn]
  change firstSpan w (firstSpan w _)=_
  cases w <;> simp [firstSpan]

end
end SlabHeat3D
