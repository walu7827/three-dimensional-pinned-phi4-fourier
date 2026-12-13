import SlabHeat3D.Crossing232Free
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {ν ℓ T : ℝ} (p : 0<ν) (hl : 0<ℓ)
local notation "ρ" => cellLaw.prod waveLaw
local notation "μ(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)

/-- R25 (229) in volume units. E and I are the two responses per
(n+1)M². This restores exactly the area and the number of bonds. -/
def volumeFlux232 (n : ℕ) (E I : ℝ → ℂ) (t : ℝ) :=
  (((n:ℂ)+1)*E t+((n:ℂ)+1)/n*(∫ s in (0:ℝ)..t,I s))/(t:ℂ)

theorem rescale232 {ε : ℝ} (he : 0<ε) (ht : 0<T)
    (n : ℕ) (E I : ℝ → ℂ) :
    volumeFlux232 n E I (T/ε^2) =
      (((((n:ℝ)+1)*ε^2:ℝ):ℂ)*E (T/ε^2)+
       ((((n:ℝ)+1)/n:ℝ):ℂ)*(∫ t in Ioc 0 T,I (t/ε^2)))/(T:ℂ) := by
  rw [volumeFlux232,←intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_div I (pow_ne_zero 2 he.ne'),zero_div,Complex.real_smul]
  push_cast
  rw [div_div_eq_mul_div]
  ring

variable {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))

include he scale in
theorem prefactors232 :
    Tendsto (fun n : ℕ => ((((n:ℝ)+1)*ε n^2:ℝ):ℂ)) atTop (𝓝 (ℓ:ℂ)) ∧
    Tendsto (fun n : ℕ => ((((n:ℝ)+1)/n:ℝ):ℂ)) atTop (𝓝 1) := by
  have l := scale.add ((flight_coupling_limits he scale).1.pow 2)
  simp only [zero_pow (by decide : 2≠0),add_zero] at l
  have r : Tendsto (fun n : ℕ => ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    have w := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1
    rw [add_zero] at w
    apply w.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div,div_self (by positivity : (n:ℝ)≠0),one_div]
    rfl
  constructor
  · apply (Complex.continuous_ofReal.continuousAt.tendsto.comp l).congr
    intro n
    simp [add_mul]
  · simpa only [Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp r

include he scale p hl in
theorem limit232 (ht : 0<T) (E I : ℕ → ℝ → ℂ)
    (e : Tendsto (fun n => E n (T/ε n^2)) atTop (𝓝 (zeroCollisionPair ν ℓ T storage231)))
    (i : ∀ t ∈ Ioc 0 T,Tendsto (fun n => I n (t/ε n^2)) atTop
      (𝓝 (zeroCollisionPair ν ℓ t (current231 ν))))
    {K : ℝ} (b : ∀ᶠ n in atTop,ContinuousOn (I n) (Ici 0) ∧
      ∀ t : ℝ,0≤t → ‖I n t‖≤K) :
    Tendsto (fun n => volumeFlux232 n (E n) (I n) (T/ε n^2)) atTop
      (𝓝 (bathAverage ν (freeExit ν ℓ) T)) := by
  have w : Tendsto (fun n => ∫ t in Ioc 0 T,I n (t/ε n^2)) atTop
      (𝓝 (∫ t in Ioc 0 T,zeroCollisionPair ν ℓ t (current231 ν))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [b] with n hn
      exact (hn.1.comp (continuousOn_id.div_const _) (fun t h =>
        div_nonneg h.1.le (sq_nonneg _))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [b] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
      exact hn.2 _ (div_nonneg h.1.le (sq_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
      exact i t h
  obtain ⟨l,r⟩ := prefactors232 he scale
  have h := ((l.mul e).add (r.mul w)).div_const (T:ℂ)
  rw [one_mul,free_bath232 p hl] at h
  apply h.congr'
  filter_upwards [scale.eventually_const_lt hl] with n hn
  have ep : 0<ε n := lt_of_le_of_ne (he n) (fun z => by rw [←z] at hn; simp at hn)
  exact (rescale232 ep ht n (E n) (I n)).symm

end
end SlabHeat3D
