import SlabHeat3D.Mixed44Average
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Δ" => Matrix.of (delta44 U ν ε)

/-- Keep the original oscillatory integral up to the site RMS estimate.
Only the positive majorant is extended to the full time window. -/
theorem mixed44_time (A Y : Mat) (j r z : Fin 4) {B L K : ℝ}
    (b : 0≤B) (l : 0≤L) (ξ : ℝ)
    (h : ∀ t,0≤t →
      siteRMS44 (fun i => primitive44 U (driftPair44 U Δ) A j r 0 z i t)≤
        ε^2*longRows44 ν K^4*rms44
          (pairBoard44 U t (complexChart U⁻¹) Y (energyPair44 U ν ε))) :
    siteRMS44 (integratedDrift44 U Δ A j r 0 z L (B*n) ξ)≤
      ((n:ℝ)*ε^2)*longRows44 ν K^4*mixedAverage44 U ν ε B Y := by
  let f := primitive44 U (driftPair44 U Δ) A j r 0 z
  let g := fun t => rms44 (pairBoard44 U t (complexChart U⁻¹) Y (energyPair44 U ν ε))
  let d := ε^2*longRows44 ν K^4
  have c (i) : Continuous (f i) := primitive44_cont p a s _ _ _ _ _ _ _
  have r₁ : Continuous (fun t => siteRMS44 (fun i => f i t)) :=
    continuous_const.mul (reading_length_cont c)
  have r₂ : Continuous (fun t => d*g t) := continuous_const.mul (mixed44_cont _ _ _ _)
  have u := setIntegral_mono_on (μ:=volume) (s:=Ioc L (B*n))
    r₁.integrableOn_Ioc r₂.integrableOn_Ioc measurableSet_Ioc
    (fun t ht => h t (l.trans ht.1.le))
  have v : (∫ t in Ioc L (B*n),d*g t)≤∫ t in Ioc 0 (B*n),d*g t :=
    setIntegral_mono_set r₂.integrableOn_Ioc
      (Eventually.of_forall fun _ => mul_nonneg (show 0≤d by unfold d; positivity) (rms44_nonneg _))
      (Eventually.of_forall fun _ ht => ⟨l.trans_lt ht.1,ht.2⟩)
  refine ((site44_time c L (B*n) ξ).trans (u.trans v)).trans_eq ?_
  have w := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=B) g (n:ℝ)
  rw [mul_zero,mul_comm (n:ℝ) B,intervalIntegral.integral_of_le b,
    intervalIntegral.integral_of_le (mul_nonneg b (Nat.cast_nonneg _)),smul_eq_mul] at w
  rw [integral_const_mul,←w]
  change d*((n:ℝ)*mixedAverage44 U ν ε B Y)=_
  unfold d
  ring

theorem mixed44_drift (hp : 0<ε) {A : Mat} {B L K : ℝ}
    (k : 0≤K) (h : PairBound A K) (b : 0≤B) (l : 0≤L) (ξ : ℝ) :
    size44 (driftTrace44 U ν ε A L (B*n) ξ)≤
      9*(((n:ℝ)*ε^2)*longRows44 ν K^4)*
        (mixedAverage44 U ν ε B (moveRows44 A)+mixedAverage44 U ν ε B (complexChart U⁻¹)) := by
  have v := mixed44_time (K:=K) p a s A (moveRows44 A) 0 0 3 b l ξ
    (fun _ ht => (parts44_reads p a s hp k h ht).1)
  have w := mixed44_time (K:=K) p a s A (complexChart U⁻¹) 0 3 0 b l ξ
    (fun _ ht => (parts44_reads p a s hp k h ht).2)
  exact ((liftPair44_size _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add v w) (by norm_num))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
