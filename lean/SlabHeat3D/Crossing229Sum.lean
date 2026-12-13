import SlabHeat3D.Crossing229Impulse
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

theorem initial_sum229 (hn : 0<n) (V : Mat) (ν ε : ℝ) (v : Field n M) :
    impulseSum229 V (storage229 ν ε v) 0=(area M:ℂ)/2 := by
  simp only [impulseSum229,signal_zero229,impulse_initial229 hn,sum_const,card_univ,
    nsmul_eq_mul,BathPort,Fintype.card_prod,Fintype.card_bool,ZMod.card,area]
  push_cast
  ring

theorem sum_deriv229 (hn : 0<n) (t : ℝ) :
    HasDerivAt (impulseSum229 (M:=M) U (storage229 ν ε C))
      (-impulseSum229 U flow229 t/n-(area M:ℂ)*harmonicCorr233 U t) t := by
  have a : (area M:ℂ)≠0 := by apply Complex.ofReal_ne_zero.mpr; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have h := HasDerivAt.fun_sum (u:=univ) fun o : BathPort M => fun _ =>
    ((energy_deriv229 hν he hs (impulse229 (n:=n) o) t).ofReal_comp.const_mul (faceSign o))
  apply h.congr_deriv
  change (∑ o : BathPort M,faceSign o*((-flow229 (signal229 U o t).1
      (signal229 U o t).2/n-power229 (signal229 U o t).2:ℝ):ℂ))=_
  rw [harmonic_face233,←mul_assoc,show (area M:ℂ)*(1/(2*(area M:ℂ)))=1/2 by field_simp]
  simp only [impulseSum229,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_natCast,signal_power229 hn,←sum_neg_distrib,Finset.sum_div,
    mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem flow_cont229 : Continuous (impulseSum229 (n:=n) (M:=M) U flow229) := by
  refine continuous_finset_sum _ fun o _ => continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  have c : Continuous (signal229 (n:=n) U o) :=
    continuous_iff_continuousAt.mpr fun t =>
      (physical_hartree_state_derivative hν zero_le_one he hs (impulse229 o) t).continuousAt
  unfold flow229 sectionCurrent
  fun_prop

end
end SlabHeat3D
