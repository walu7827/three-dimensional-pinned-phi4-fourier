import SlabHeat3D.Transfer44Position
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Vol" => slabVolume n M

/-- Site RMS in (126), normalized by the physical volume. -/
def siteRMS44 (v : S → ℂ) := (Real.sqrt Vol)⁻¹*cLength v

theorem site44_sup {v : S → ℂ} {d : ℝ} (p : 0≤d) (h : ∀ i,‖v i‖≤d) :
    siteRMS44 v≤d := by
  have e := diagonal44_constant (n:=n) (M:=M) d
  rw [abs_of_nonneg p] at e
  refine le_trans ?_ e.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] using h i) 2

theorem site44_frame {A : S → S → ℂ} {b : ℝ} (k : 0≤b) (h : ReturnFrame A b)
    (v : S → ℂ) : siteRMS44 (fun l => ∑ i,v i*A i l)≤b*siteRMS44 v := by
  unfold siteRMS44
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (return_frame_flip k h v) (by positivity)

theorem site44_add (v w : S → ℂ) :
    siteRMS44 (fun i => v i+w i)≤siteRMS44 v+siteRMS44 w := by
  unfold siteRMS44
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (coeff_add v w) (by positivity)

theorem site44_sub (v w : S → ℂ) :
    siteRMS44 (fun i => v i-w i)≤siteRMS44 v+siteRMS44 w := by
  unfold siteRMS44
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (coeff_sub v w) (by positivity)

theorem site44_mul (c : ℂ) (v : S → ℂ) :
    siteRMS44 (fun i => c*v i)=‖c‖*siteRMS44 v := by
  rw [siteRMS44,length_mul,siteRMS44,mul_left_comm]

theorem site44_time {f : S → ℝ → ℂ} (c : ∀ i,Continuous (f i)) (L T ξ : ℝ) :
    siteRMS44 (fun i => ∫ t in Ioc L T,portPhase ξ t*f i t)≤
      ∫ t in Ioc L T,siteRMS44 (fun i => f i t) := by
  have g : Continuous (fun t => cLength (fun i => f i t)) := reading_length_cont c
  have e := length_integral_le (μ:=volume.restrict (Ioc L T))
    (f:=fun t i => portPhase ξ t*f i t)
    (fun i => ((phase_cont ξ).mul (c i)).integrableOn_Ioc) g.integrableOn_Ioc
    (Eventually.of_forall fun t => by rw [length_mul,port_phase_unit,one_mul])
  unfold siteRMS44
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem site44_interval {f : S → ℝ → ℂ} (c : ∀ i,Continuous (f i))
    {L T d : ℝ} (l : 0≤L) (b : 0≤T) (ξ : ℝ)
    (h : ∀ t,0≤t → siteRMS44 (fun i => f i t)≤d) :
    siteRMS44 (fun i => ∫ t in Ioc L T,portPhase ξ t*f i t)≤T*d := by
  have g : Continuous (fun t => siteRMS44 (fun i => f i t)) :=
    continuous_const.mul (reading_length_cont c)
  refine (site44_time c L T ξ).trans ((setIntegral_mono_set
    (s:=Ioc L T) (t:=Ioc 0 T) g.integrableOn_Ioc
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (coeff_nonneg _))
    (Eventually.of_forall fun _ ht => ⟨l.trans_lt ht.1,ht.2⟩)).trans ?_)
  have e := setIntegral_mono_on (μ:=volume) (s:=Ioc 0 T) g.integrableOn_Ioc
    (continuous_const (y:=d)).integrableOn_Ioc measurableSet_Ioc (fun t ht => h t ht.1.le)
  rw [←intervalIntegral.integral_of_le b (f:=fun _ => d),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  exact e

end
end SlabHeat3D.EulerSum
