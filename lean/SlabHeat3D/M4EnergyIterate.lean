import SlabHeat3D.M4DirEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# M4: iterating the interval energy step over the slab

pr:dir-energy (technical.tex, "The final time value"): on successive fixed intervals
`E(r)\le qE(r-T_0)+C\int_{r-T_0}^r\chi^2+\eta_n`, `q<1`, `r\ge T_0`; on the first interval the data
vanish. After the forcing stops (`\chi=0` beyond `R-T_0`) there are free intervals. Here: the uniform
bound `\sup_{[0,B]}E\le(CXT_0+\eta)/(1-q)` and the decay `E(r)\le q^M\cdot(\dots)+\eta/(1-q)` once
`R<r-MT_0` (`energy_iterate`). The single point `T_1` of the first interval where the weight switch
sits is reached by continuity of `E`.
-/

namespace SlabHeat3D
open Filter Topology Set MeasureTheory FiniteMin

theorem energy_iterate {E χ2 : ℝ → ℝ} {q T0 T1 B Cs X η R : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hT1 : 0 < T1) (hT10 : T1 < T0) (hTB : T0 ≤ B) (hTR : T0 ≤ R) (hX : 0 ≤ X) (hCs : 0 ≤ Cs) (hη : 0 ≤ η)
    (hχc : Continuous χ2) (hχ0 : ∀ r,0 ≤ χ2 r) (hχX : ∀ r ∈ Icc 0 B,χ2 r ≤ X) (hχR : ∀ r,R-T0 < r → χ2 r=0)
    (hE0 : E 0=0) (hEc : ContinuousOn E (Icc 0 T0))
    (hstep : ∀ r1 ∈ Icc T0 B,E r1 ≤ q*E (r1-T0)+Cs*(∫ r in (r1-T0)..r1,χ2 r)+η)
    (hfirst : ∀ r1 ∈ Ico 0 T0,r1 ≠ T1 → E r1 ≤ q*E 0+Cs*(∫ r in (0)..r1,χ2 r)+η) :
    (∀ r ∈ Icc 0 B,E r ≤ (Cs*X*T0+η)/(1-q)) ∧
    ∀ M : ℕ,∀ r ≤ B,R < r-M*T0 → E r ≤ q^M*((Cs*X*T0+η)/(1-q))+η/(1-q) := by
  set A := Cs*X*T0+η
  have hT0 : 0 < T0 := by linarith
  have hA : 0 ≤ A := by positivity
  have hint : ∀ a b,a ≤ b → Icc a b ⊆ Icc 0 B → (∫ r in a..b,χ2 r) ≤ X*(b-a) := by
    intro a b hab hs
    have := intervalIntegral.integral_mono_on hab (hχc.intervalIntegrable (μ:=volume) a b) (intervalIntegrable_const)
      (fun r hr => hχX r (hs hr))
    simpa [mul_comm] using this
  let a : ℝ → ℝ := fun r => if r ≤ R then A else η
  have hηA : η ≤ A := by have : 0 ≤ Cs*X*T0 := by positivity
                         linarith
  have ha : ∀ r,0 ≤ r → r ≤ B → a r ≤ A := fun r _ _ => by
    simp only [a]; split_ifs <;> linarith
  -- the first interval away from `T_1`
  have hf' : ∀ r1 ∈ Ico 0 T0,r1 ≠ T1 → E r1 ≤ A := by
    intro r1 hr hr1
    have h := hfirst r1 hr hr1
    rw [hE0,mul_zero,zero_add] at h
    have := hint 0 r1 hr.1 (Icc_subset_Icc le_rfl (by linarith [hr.2]))
    have : Cs*(∫ r in (0)..r1,χ2 r) ≤ Cs*X*T0 := by
      calc Cs*(∫ r in (0)..r1,χ2 r) ≤ Cs*(X*(r1-0)) := mul_le_mul_of_nonneg_left this hCs
        _ ≤ Cs*X*T0 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hX) hCs
    linarith
  have hT1E : E T1 ≤ A := by
    have hc : ContinuousWithinAt E (Ioo 0 T1) T1 :=
      (hEc T1 ⟨hT1.le,hT10.le⟩).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hT10.le))
    rw [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT hT1] at hc
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hT1] with r hr
    exact hf' r ⟨hr.1.le,by linarith [hr.2]⟩ (ne_of_lt hr.2)
  have hfirst' : ∀ r,0 ≤ r → r < T0 → E r ≤ a r := by
    intro r h0 h1
    have : a r=A := by simp only [a]; rw [if_pos (by linarith)]
    rw [this]
    rcases eq_or_ne r T1 with h|h
    · rw [h]; exact hT1E
    · exact hf' r ⟨h0,h1⟩ h
  have hstep' : ∀ r,T0 ≤ r → r ≤ B → E r ≤ q*E (r-T0)+a r := by
    intro r h0 h1
    have h := hstep r ⟨h0,h1⟩
    simp only [a]
    split_ifs with hr
    · have := hint (r-T0) r (by linarith) (Icc_subset_Icc (by linarith) h1)
      have : Cs*(∫ r in (r-T0)..r,χ2 r) ≤ Cs*X*T0 := by
        calc Cs*(∫ r in (r-T0)..r,χ2 r) ≤ Cs*(X*(r-(r-T0))) := mul_le_mul_of_nonneg_left this hCs
          _ = Cs*X*T0 := by ring
      linarith
    · have hz : (∫ u in (r-T0)..r,χ2 u)=0 := by
        rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (fun u hu => ?_)]
        · simp
        · rw [uIcc_of_le (by linarith)] at hu
          exact hχR u (by push Not at hr; linarith [hu.1])
      rw [hz,mul_zero,add_zero] at h; exact h
  refine ⟨fun r hr => dir_energy_uniform hq0 hq1 hT0 hA hstep' hfirst' ha r hr.1 hr.2,?_⟩
  intro M r hB hr
  exact dir_energy_tail hq0 hq1 hT0 hA hstep' hfirst' ha (R:=R) (by linarith) hη
    (fun r hr _ => by simp only [a]; rw [if_neg (by linarith)]) M r hB hr

end SlabHeat3D
