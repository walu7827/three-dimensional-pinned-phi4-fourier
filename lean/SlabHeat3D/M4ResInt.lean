import SlabHeat3D.M4ReadCont

/-!
# M4: the read-back residual, integrated over the slab time

`weakTest2_of_zPol` asks for `∫_0^B|\text{residual}(r)|`. By `residual_abs_le` the residual splits into
the five read-back items; all readings are continuous in `r` (`M4ReadCont`), so the integral of the
bound is the sum of the integrals of the items (`residual_int_le`): the first grade, the middle grades,
the top grade, the artificial damping and the last rise.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs

set_option maxHeartbeats 4000000 in
/-- **The integrated read-back residual.** -/
theorem residual_int_le (b0 Hh : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (C : Matrix J J ℝ) (hχ : Continuous χ) (P : ℕ)
    (Eg : ∀ k,symmetricTensors J (2*k+1+1) ≃ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (Qg : ∀ k,symmetricTensors J (2*k+1+1) →ₗ[ℂ] symmetricTensors J (2*k+1+1))
    (h : ∀ k,SlotArray J (2*k+2)) (mm : ℕ) {B : ℝ} (hB : 0 ≤ B) (q : ℝ) :
    ∫ r in (0)..B,|(∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
      riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-χ r*q| ≤
    (∫ r in (0)..B,|lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-χ r*q|)+
      ∑ i ∈ range mm,(∫ r in (0)..B,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
        lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)|)+
      (∫ r in (0)..B,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm|)+
      (∫ r in (0)..B,∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i|)+
      (∫ r in (0)..B,|riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm|) := by
  have cL := fun i => lvL_cont hε hs b0 Hh sc a τ z χ C hχ P Eg h i
  have cA := fun i => lvA_cont hε hs b0 Hh sc a τ z χ C hχ P Eg Qg h i
  have cG := fun i => lvG_cont hε hs b0 Hh sc a τ z χ C hχ P Eg h i
  have cS := fun i => lvS_cont hε hs b0 Hh sc a τ z χ C hχ P Eg h i
  have cR := riseRd_cont hε hs b0 Hh sc a τ z χ C hχ P Eg h mm
  have i1 : Continuous fun r => |lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-χ r*q| :=
    ((cL 0).sub (hχ.mul continuous_const)).abs
  have i2 : ∀ i,Continuous fun r => |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
      lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)| :=
    fun i => (((cA i).add (cG i)).add (cL (i+1))).abs
  have i3 : Continuous fun r => |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+
      lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm| := ((cA mm).add (cG mm)).abs
  have i4 : Continuous fun r => ∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i| :=
    continuous_finset_sum _ fun i _ => (cS i).abs
  have i5 := cR.abs
  have hsum : Continuous fun r => ∑ i ∈ range mm,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
      lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)| :=
    continuous_finset_sum _ fun i _ => i2 i
  have hg := ((((i1.add hsum).add i3).add i4).add i5)
  have key : (∫ r in (0)..B,|(∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
      riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-χ r*q|) ≤
      ∫ r in (0)..B,(|lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-χ r*q|+
        ∑ i ∈ range mm,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
          lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)|+
        |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm|+
        ∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i|+
        |riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm|) := by
    by_cases hi : IntervalIntegrable (fun r => |(∑ i ∈ range (mm+1),levelRd (ε:=ε) Eg Qg (U)⁻¹
        (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => (yTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp)
        (fun i => sym_of_fixed (zTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r))
        (fun i => sym_of_fixed (yTTr_fixed hε hs b0 Hh sc a τ z χ C hχ P i r)) h i)-
      riseRd (ε:=ε) Eg (U)⁻¹ (fun i => (zTTr hε hs b0 Hh sc a τ z χ C P i r).ofLp) h mm-χ r*q|) volume 0 B
    · exact intervalIntegral.integral_mono_on hB hi (hg.intervalIntegrable _ _) fun r _ =>
        residual_abs_le hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm (χ r*q)
    · rw [intervalIntegral.integral_undef hi]
      exact intervalIntegral.integral_nonneg hB fun r _ => by positivity
  refine key.trans (le_of_eq ?_)
  have j4 : IntervalIntegrable (fun r => |lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-χ r*q|+
        ∑ i ∈ range mm,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
          lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)|+
        |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm|+
        ∑ i ∈ range (mm+1),|lvS hε hs b0 Hh sc a τ z χ C hχ P r Eg h i|) volume 0 B :=
    ((((i1.add hsum).add i3).add i4)).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun r => |lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-χ r*q|+
        ∑ i ∈ range mm,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
          lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)|+
        |lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h mm+lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h mm|) volume 0 B :=
    (((i1.add hsum).add i3)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun r => |lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h 0-χ r*q|+
        ∑ i ∈ range mm,|lvA hε hs b0 Hh sc a τ z χ C hχ P r Eg Qg h i+
          lvG hε hs b0 Hh sc a τ z χ C hχ P r Eg h i+lvL hε hs b0 Hh sc a τ z χ C hχ P r Eg h (i+1)|) volume 0 B :=
    (i1.add hsum).intervalIntegrable _ _
  rw [intervalIntegral.integral_add j4 (i5.intervalIntegrable _ _),
    intervalIntegral.integral_add j3 (i4.intervalIntegrable _ _),
    intervalIntegral.integral_add j2 (i3.intervalIntegrable _ _),
    intervalIntegral.integral_add (i1.intervalIntegrable _ _) (hsum.intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum fun i _ => (i2 i).intervalIntegrable _ _]

end
end SlabHeat3D
