import SlabHeat3D.M4EnergyIterate
import SlabHeat3D.M4WeightCont

/-!
# M4: the interval steps feed the energy iteration

`interval_energy` gives, on an interval `[r_a,r_1]` of length `\le T_0`,
`E(r_1)\le(1-ξ)^4E(r_a)+∫_{r_a}^{r_1}(C_{src}χ^2+K)+η_1` with `K=(2(m+1)+1)η_0`. Since `r_1-r_a\le T_0`,
this is the step of `energy_iterate` with `η=KT_0+η_1` (`interval_iter`): the sup bound
`E\le(C_{src}XT_0+η)/(1-q)` and, after the source is off, the decay `q^M(\dots)+η/(1-q)`. The energy
`E(r)=\sum_i(1+ξ)^{2i+4}‖w_iZ_i(r)‖^2` of the summed tensors vanishes at `r=0` (`recZ_zero`) and is
continuous (`slabSum_cont`).
-/

namespace SlabHeat3D
open Set Finset

theorem integral_split_le {χ2 : ℝ → ℝ} (hχ : Continuous χ2) {Cs K a b T0 : ℝ} (hK : 0 ≤ K) (hab : a ≤ b)
    (hT : b-a ≤ T0) : (∫ r in a..b,(Cs*χ2 r+K)) ≤ Cs*(∫ r in a..b,χ2 r)+K*T0 := by
  rw [intervalIntegral.integral_add ((hχ.intervalIntegrable a b).const_mul Cs) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  have := mul_le_mul_of_nonneg_right hT hK
  linarith

/-- **The interval steps give the energy iteration.** -/
theorem interval_iter {E χ2 : ℝ → ℝ} {q T0 T1 B Cs X K η1 R : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT1 : 0 < T1) (hT10 : T1 < T0) (hTB : T0 ≤ B) (hTR : T0 ≤ R) (hX : 0 ≤ X) (hCs : 0 ≤ Cs) (hK : 0 ≤ K)
    (hη1 : 0 ≤ η1) (hχc : Continuous χ2) (hχ0 : ∀ r,0 ≤ χ2 r) (hχX : ∀ r ∈ Icc 0 B,χ2 r ≤ X)
    (hχR : ∀ r,R-T0 < r → χ2 r=0) (hE0 : E 0=0) (hEc : ContinuousOn E (Icc 0 T0))
    (hstep : ∀ r1 ∈ Icc T0 B,E r1 ≤ q*E (r1-T0)+(∫ r in (r1-T0)..r1,(Cs*χ2 r+K))+η1)
    (hfirst : ∀ r1 ∈ Ico 0 T0,r1 ≠ T1 → E r1 ≤ q*E 0+(∫ r in (0)..r1,(Cs*χ2 r+K))+η1) :
    (∀ r ∈ Icc 0 B,E r ≤ (Cs*X*T0+(K*T0+η1))/(1-q)) ∧
    ∀ M : ℕ,∀ r ≤ B,R < r-M*T0 → E r ≤ q^M*((Cs*X*T0+(K*T0+η1))/(1-q))+(K*T0+η1)/(1-q) := by
  have hT0 : 0 < T0 := by linarith
  refine energy_iterate hq0 hq1 hT1 hT10 hTB hTR hX hCs (by positivity) hχc hχ0 hχX hχR hE0 hEc
    (fun r1 hr => ?_) (fun r1 hr hr1 => ?_)
  · have h := hstep r1 hr
    have := integral_split_le hχc (Cs:=Cs) hK (by linarith : r1-T0 ≤ r1) (by linarith : r1-(r1-T0) ≤ T0)
    linarith
  · have h := hfirst r1 hr hr1
    have := integral_split_le hχc (Cs:=Cs) hK hr.1 (by linarith [hr.2] : r1-0 ≤ T0)
    linarith

end SlabHeat3D
