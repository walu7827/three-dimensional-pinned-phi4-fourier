import SlabHeat3D.BareSlotRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open private separate_reads from SlabHeat3D.PolarLine

def bareWorkLine (ν t : ℝ) (h f : Fn) (a b : Bool) :=
  shiftLink (bareSlotRow ν h a) (bareMovingRow ν f t b)

/-- Read the wave on the propagated side. The other side has the
opposite wave and conjugate polarization, with no momentum reversal. -/
theorem bare_work_line_polar (p : 0<ν) (t : ℝ) (h f : Fn) (a b : Bool) (x : PacketPoint) :
    bareWorkLine ν t h f a b (reverseWave x)=∑ s,lineWeight ν t x s*
      (if a then -Complex.I*bareSignedLeg ν h x s else 1)*
      (if b then Complex.I*bareSignedLeg ν f x s else 1) := by
  have e := separate_reads (bareSlotRow ν f b x) (bareSlotRow ν h a (reverseWave x))
    (fun _ => 1) (fun s => Complex.exp (lineRate (bareFrequency ν x) s*t))
  simp only [one_mul,mul_one,bare_slot_read p,bare_slot_conj p] at e
  simp only [bareWorkLine,shiftLink,bare_wave_twice,bare_moving_row p,barePolarFlow]
  simp_rw [mul_comm (bareSlotRow ν h a (reverseWave x) _) (∑ _,_)]
  rw [e]
  have d : displacementRead (bareFrequency ν x)^2=1/(2*(bareFrequency ν x:ℂ)^2) := by
    have v : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    rw [displacementRead,div_pow,v,inv_pow]
    simp only [div_eq_mul_inv,mul_inv,one_mul,mul_comm]
  apply sum_congr rfl
  intro s _
  rw [lineWeight,div_eq_mul_one_div,←d]
  ring

theorem bare_closed_neg (k : FreeWaves) (i : Fin 4) : closedWaves (-k) i= -closedWaves k i := by
  fin_cases i <;> simp [closedWaves,lastWave]
  abel

theorem bare_free_neg : MeasurePreserving (fun k : FreeWaves => -k) freeLaw freeLaw :=
  reverse_wave_law.prod (reverse_wave_law.prod reverse_wave_law)

theorem bare_free_change (T : FreeWaves → FreeWaves) (t : Function.Involutive T)
    (m : MeasurePreserving T freeLaw freeLaw) (f : FreeWaves → ℂ) :
    (∫ z,f (T z) ∂freeLaw)=∫ z,f z ∂freeLaw :=
  m.integral_comp (MeasurableEquiv.ofInvolutive _ t m.measurable).measurableEmbedding f

theorem bare_paired_polar (p : 0<ν) (t : ℝ) (h f : Fn) (X : ℝ) (i j : Fin 4) (k : FreeWaves) :
    pairedProduct (bareWorkLine ν t h f) X i j (-k)=
    ∑ s : FourSigns,(∏ r,lineWeight ν t (X,closedWaves k r) (s r))*
      (-Complex.I*bareSignedLeg ν h (X,closedWaves k i) (s i))*
      (Complex.I*bareSignedLeg ν f (X,closedWaves k j) (s j)) := by
  have e (w : SlabWave) : (X,-w)=reverseWave (X,w) := rfl
  simp only [pairedProduct,chosenLine,bare_closed_neg,e,bare_work_line_polar p,decide_eq_true_eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  simp only [prod_mul_distrib,Fintype.prod_ite_eq']

end
end SlabHeat3D
