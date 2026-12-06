import SlabHeat3D.GrowingSumBound
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

theorem source_time_scale {B : ℝ} (hb : 0≤B) (n : ℕ) :
    Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B := by
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
  linarith

/-- The frequency integrand of R21 (181) in energy coordinates.
It contains no cutoff or later duration. The two rises retain the
true sixth-degree Appell correction and the source is nonlinear. -/
def densityFrequency {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
    (T : ℝ) (w b : ℝ → ℂ) (K : ℝ → ComplexSlots (SlabCoord (Site n M)) 2) (η : ℝ) :=
  let U := hartreeEnergyRoot n M hν hg he hs
  b η*sourceRead ν g ε T (η/n) (energyAppellTensor U (gibbs n M ν g ε)
    (complexRaise U⁻¹ (layerIntegral U T (fun t => w t*portPhase (η/n) t)
      (complexRaise U⁻¹ (K η)))))

/-- R21 (182) from (184) with the actual §4 choice. Only the
physical identifications and the input bounds from (88), (111)
and (130) remain external. In particular no choice of k, degree
smallness, time budget or tail estimate is an assumption. -/
theorem macro_weight_estimate {ν B A H : ℝ} (hν : 0<ν) (hb : 0<B)
    (ha : 0≤A) (hp : 1≤H) :
    ∃ L : ℝ,0<L ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (he : 0≤ε),ε*Real.sqrt n≤H →
    ∃ hs : 3*ε<ν^4,∀ (w b : ℝ → ℂ),
      MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))) →
      Integrable b → (∀ r,B≤r → (∫ η : ℝ,portPhase η r*b η)=0) →
    ∀ (s : Set ℝ) (v : ℝ → ComplexSlots (SlabCoord (Site n M)) 2) (G : ℝ),
      MeasurableSet s → (∀ t ∈ s,0≤t) → (∀ i,IntegrableOn (fun t => v t i) s) →
      0≤G → (∀ η (x : SlabCoord (Site n M) → ℂ),
        cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤G^2*cMass x) →
      let f := densityFrequency hν (by norm_num : (0:ℝ)≤1) he hs (B*n) w b (frequencyInput n M s v)
      Integrable f ∧ ‖∫ η,f η‖≤L*(∫ η,‖b η‖)*G*
        (timeSize (B*n) w/Real.sqrt n+markIntegral (B*n) w) := by
  obtain ⟨E,c,C,ep,es,_,cp,p⟩ := macro_density_sum hν hb ha
  have pos := density_constant_pos c hp
  refine ⟨Real.sqrt B*densityConstant c H*Real.sqrt 2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,growing_coupling_small ep H,
    growing_degree_small (H:=H) cp.le,growing_durations B,growing_sum_bound B c hp]
    with n hn small degree dur cost
  intro M inst aspect ε he scale
  have le := small ε scale
  have hs : 3*ε<ν^4 := by linarith
  refine ⟨hs,?_⟩
  intro w b hw ib kernel s v G ms nonneg hv gp op
  obtain ⟨i,e⟩ := p n M hn aspect ε he le hs (windowCount n+1) (growingWindows B n) w b
    (Nat.succ_pos _) (degree ε he scale) rfl (growing_total B n _) dur
    (growing_antitone B n _) hw ib kernel s v G ms nonneg hv gp op
  refine ⟨i,e.trans ?_⟩
  have a := mark_integral_nonneg (B*n) w
  have d : 0≤timeSize (B*n) w := Real.sqrt_nonneg _
  have z := cost ε _ _ he scale a d
  have bi : 0≤∫ η,‖b η‖ := integral_nonneg fun _ => norm_nonneg _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right z (by positivity : 0≤Real.sqrt 2*G))
    (Real.sqrt_nonneg _)) bi).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (source_time_scale hb.le n) (by positivity)) bi).trans_eq (by ring)

end
end SlabHeat3D
