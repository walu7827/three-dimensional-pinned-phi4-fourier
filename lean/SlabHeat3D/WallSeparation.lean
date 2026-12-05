import SlabHeat3D.FlightGeometry
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Choose the stopping point strictly before collision J+1 on the
limiting ray. A positive macroscopic gap then works on the moving boards. -/
theorem unpaired_separation {d b : ℕ → ℝ} {D X T : ℝ} (hD : 0<D)
    (hd : Tendsto d atTop (𝓝 D)) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (s : Bool) (k : ℝ) (g : 𝓢(ℝ,ℂ)) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ n : ℕ in atTop,
      let P : FlightData n := ⟨d n,s,k,b n,g⟩
      ∀ t ∈ Set.Icc 0 (T*n),
        δ*n≤|wallRow n (!P.wall)-flightCenter P 0 t| ∧
        δ*n≤|wallRow n (imageWall P.wall J)-flightCenter P J t| := by
  let w := firstWall s k
  have a : firstSpan w X<1 := by cases w <;> simp [firstSpan] <;> linarith [hx.1,hx.2]
  have f : Continuous (firstSpan w) := by cases w <;> unfold firstSpan <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have c : ContinuousAt (fun z => normalTravel z k) D := by
    have a : ContinuousAt (fun z => bandFrequency z k) D := by unfold bandFrequency; fun_prop
    exact continuousAt_const.div a (band_frequency_pos hD k).ne'
  have l := (f.tendsto X).comp hb
  have r := (l.add_const (J:ℝ)).sub ((c.tendsto.comp hd).mul_const T)
  have u := l.const_sub 1
  obtain ⟨δ,hδ,e⟩ := exists_between (lt_min (sub_pos.mpr a) (sub_pos.mpr stop))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [u.eventually (lt_mem_nhds (lt_min_iff.mp e).1),
    r.eventually (lt_mem_nhds (lt_min_iff.mp e).2),hd.eventually (lt_mem_nhds hD),
    eventually_gt_atTop 0] with n hu hr hn np
  intro P t ht
  have q : 0≤normalTravel (d n) k := div_nonneg (abs_nonneg _) (band_frequency_pos hn k).le
  change δ<1-firstSpan w (b n/n) at hu
  change δ<firstSpan w (b n/n)+J-normalTravel (d n) k*T at hr
  have z := unpaired_distances P np J t
  constructor
  · apply le_trans _ z.1
    exact (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg n)).trans
      (le_add_of_nonneg_right (mul_nonneg q ht.1))
  · apply le_trans _ z.2
    have y := mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg n)
    rw [sub_mul,mul_assoc (normalTravel _ _)] at y
    exact y.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 q) _)

end
end SlabHeat3D
