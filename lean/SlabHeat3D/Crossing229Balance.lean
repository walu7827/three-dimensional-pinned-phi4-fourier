import SlabHeat3D.Crossing229Sum
import SlabHeat3D.Crossing232Scale
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "Y" => hartreeState U U⁻¹

private theorem tent_balance229 {T : ℝ} (ht : 0<T) {F k : ℝ → ℂ} {D : ℂ}
    (c : Continuous k) (d : ∀ s,HasDerivAt F (-D*k s) s) :
    (∫ s in (0:ℝ)..T,F s) = T*F 0-T*D*tentReading k T := by
  have q := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=(0:ℝ)) (b:=T)
    (fun s _ => ((hasDerivAt_id' s).ofReal_comp.const_sub (T:ℂ))) (fun s _ => d s)
    (continuous_const.intervalIntegrable ..) ((continuous_const.mul c).intervalIntegrable ..)
  have e : (∫ s in (0:ℝ)..T,((T:ℂ)-s)*(-D*k s))= -(T:ℂ)*D*tentReading k T := by
    rw [tentReading,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    have ht' : (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
  simp only [Complex.ofReal_one,Complex.ofReal_zero,sub_self,sub_zero,zero_mul,
    neg_one_mul,intervalIntegral.integral_neg,e] at q
  linear_combination -q

/-- R25 (229) before writing the two signed impulse integrals as covariance traces. -/
theorem harmonic_balance229 (hn : 0<n) {T : ℝ} (ht : 0<T) :
    harmonicFlux233 (M:=M) U T=volumeFlux232 n
      (fun t => (∫ s in (0:ℝ)..t, impulseSum229 U (storage229 ν ε C) s)/(slabVolume n M:ℂ))
      (fun t => (∫ s in (0:ℝ)..t, impulseSum229 U flow229 s)/(slabVolume n M:ℂ)) T := by
  let E := impulseSum229 (n:=n) (M:=M) U (storage229 ν ε C)
  let A := impulseSum229 (n:=n) (M:=M) U flow229
  let B := fun t => ∫ s in (0:ℝ)..t,A s
  have ca : Continuous A := flow_cont229 hν he hs
  have db (t : ℝ) : HasDerivAt B (A t) t :=
    intervalIntegral.integral_hasDerivAt_right (ca.intervalIntegrable ..)
      ca.aestronglyMeasurable.stronglyMeasurableAtFilter ca.continuousAt
  have d (t : ℝ) : HasDerivAt (fun s => E s+B s/n)
      (-(area M:ℂ)*harmonicCorr233 U t) t := by
    apply ((sum_deriv229 hν he hs hn t).add ((db t).div_const (n:ℂ))).congr_deriv
    dsimp [A]
    ring
  have q := tent_balance229 ht (continuous_harmonic233 U) d
  have ce : Continuous E := continuous_iff_continuousAt.mpr fun t =>
    (sum_deriv229 hν he hs hn t).continuousAt
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun t => (db t).continuousAt
  rw [intervalIntegral.integral_add (ce.intervalIntegrable ..) ((cb.div_const _).intervalIntegrable ..),
    intervalIntegral.integral_div,show E 0=(area M:ℂ)/2 from initial_sum229 hn _ _ _ _,
    show B 0=0 from intervalIntegral.integral_same,zero_div,add_zero] at q
  have a : (area M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M)))
  have b : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have c : (n:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_pos n).ne'
  have h : (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  change 1/2-tentReading (harmonicCorr233 U) T=volumeFlux232 n
    (fun t => (∫ s in (0:ℝ)..t,E s)/(slabVolume n M:ℂ)) (fun t => B t/(slabVolume n M:ℂ)) T
  rw [volumeFlux232,intervalIntegral.integral_div,slabVolume,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  rw [eq_sub_of_add_eq q]
  field_simp
  ring

end
end SlabHeat3D
