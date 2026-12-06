import SlabHeat3D.MeanLift
import SlabHeat3D.MeanLimit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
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
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε

theorem main151_size (hp : 0<ε) {A : Mat} {d B L : ℝ} (k : 0≤d) (h : PairBound A d)
    (hb : 0≤B) (l : 0≤L) (ξ : ℝ) (v w y z : Fin 4) :
    size44 (main151 U K Δ ε A v w y z L (B*n) ξ)≤
      (ε*n)*(longRows44 ν d^2*(∫ t in Ioc (0:ℝ) B,siteRMS44 (rate151 U K Δ ε A v w (n*t)))) := by
  let f := fun t => siteRMS44 (rate151 U K Δ ε A v w t)
  have c : Continuous f := continuous151 p a s A v w
  have nn (t) : 0≤f t := mul_nonneg (by positivity) (coeff_nonneg _)
  have e (t) : siteRMS44 (fun i => -deriv (primitive150 U K Δ ε A v w i) t)=ε*f t := by
    have r : (fun i => -deriv (primitive150 U K Δ ε A v w i) t)=
        fun i => -(ε:ℂ)*rate151 U K Δ ε A v w t i := by
      funext i
      rw [rate151,neg_mul,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
    rw [r,site44_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have b := lift151_size (T:=B*n) p a s k h l ξ y z
    (fun t i => -deriv (primitive150 U K Δ ε A v w i) t)
    (fun i => (deriv151_cont p a s A v w i).neg)
  simp_rw [e] at b
  rw [integral_const_mul] at b
  have u : (∫ t in Ioc L (B*n),f t)≤∫ t in Ioc 0 (B*n),f t :=
    setIntegral_mono_set c.integrableOn_Ioc (Eventually.of_forall nn)
      (Eventually.of_forall fun _ ht => ⟨l.trans_lt ht.1,ht.2⟩)
  have q := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=B) f (n:ℝ)
  rw [mul_zero,mul_comm (n:ℝ) B,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le (mul_nonneg hb (Nat.cast_nonneg _)),smul_eq_mul] at q
  refine (b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u a) (sq_nonneg _))).trans_eq ?_
  rw [←q]
  unfold f
  ring

theorem time151_bound (hp : 0<ε) {A : Mat} {d B : ℝ} (k : 0≤d) (h : PairBound A d)
    (hb : 0≤B) (v w : Fin 4) :
    (∫ t in Ioc (0:ℝ) B,siteRMS44 (rate151 U K Δ ε A v w (n*t)))≤B*major151 ν d := by
  have c : Continuous (fun t : ℝ => siteRMS44 (rate151 U K Δ ε A v w (n*t))) :=
    (continuous151 p a s A v w).comp (continuous_const.mul continuous_id)
  have u := setIntegral_mono_on (μ:=volume) (s:=Ioc (0:ℝ) B)
    c.integrableOn_Ioc (continuous_const (y:=major151 ν d)).integrableOn_Ioc
    measurableSet_Ioc (fun _ ht => bound151 p a s hp k h (mul_nonneg (Nat.cast_nonneg _) ht.1.le) v w)
  rw [←intervalIntegral.integral_of_le hb (f:=fun _ => major151 ν d),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at u
  exact u

end
end SlabHeat3D.EulerSum
