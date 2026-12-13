import SlabHeat3D.Crossing233Trace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Q" => (fun x : Phase n M => (sigma (Prod.snd x):ℂ))

/-- Integrated face estimate (44), before cancellation of the signs. -/
theorem harmonic_norm233 :
    ∀ T : ℝ, 0<T → ‖harmonicFlux233 W T‖ ≤ 1 := by
  let f := fun (o : BathPort M) (t : ℝ) =>
    ‖faceTimeHessian W t (portLeg n o) (portLeg n o)‖
  have b (o : BathPort M) : IntegrableOn (f o) (Ioi 0) ∧
      (∫ t in Ioi 0,f o t) ≤ 1/2 := by
    refine ⟨(face_time_integrable p zero_le_one a s _ _).norm,?_⟩
    have h := ((full_face_energy p zero_le_one a s).entry_bound (signed_ports_bound M)
      (r:=0) (s:=0) le_rfl le_rfl 0 (portLeg n o) (portLeg n o)).2
    simpa [f,portEntry,portPhase,faceTimeHessian] using h
  have hm : 0<area M := by have := NeZero.pos M; unfold area; positivity
  let g := fun t => (1/(2*area M))*∑ o,f o t
  have i : IntegrableOn g (Ioi 0) :=
    (integrable_finset_sum _ (fun o _ => (b o).1)).const_mul _
  have c : (∫ t in Ioi 0,g t) ≤ 1/2 := by
    unfold g
    rw [integral_const_mul,integral_finset_sum _ (fun o _ => (b o).1)]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun o _ => (b o).2))
      (by positivity : 0≤1/(2*area M))).trans ?_
    have card : (Fintype.card (BathPort M):ℝ)=2*area M := by simp [BathPort,area,pow_two]
    rw [sum_const,card_univ,nsmul_eq_mul,card]
    exact le_of_eq (by field_simp)
  intro T ht
  have j : ‖tentReading (harmonicCorr233 W) T‖ ≤ 1/2 := by
    rw [tentReading,intervalIntegral.integral_of_le ht.le]
    refine (norm_integral_le_of_norm_le (i.mono_set Ioc_subset_Ioi_self) ?_).trans
      ((setIntegral_mono_set i (ae_of_all _ (fun t => by
        unfold g f; positivity)) (ae_of_all _ (fun _ h => h.1))).trans c)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have h1 : 0≤t/T := div_nonneg h.1.le ht.le
    have h2 : t/T≤1 := (div_le_one ht).mpr h.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h1)).trans ?_
    rw [harmonic_face233,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
    intro o _
    have s1 : ‖faceSign o‖=1 := by unfold faceSign; split <;> simp
    rw [norm_mul,s1,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_one,Complex.norm_ofNat]
  linarith

end
end SlabHeat3D
