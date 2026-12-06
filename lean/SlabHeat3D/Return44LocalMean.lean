import SlabHeat3D.Return44LocalInputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "MatRoot" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ
variable {ν ℓ L : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

/-- The remaining harmonic estimate in R14 §2, restricted to the
families actually used after (123). Its constant may depend on all
fixed shifts. This estimate still needs the mixed covariance proof. -/
def Mean44 (L : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → Pattern44) (r : ℕ) (K : ℝ),PatternFamily44 u r K →
    ∃ D : ℝ,0≤D ∧ ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (R : ℝ),1≤R → R≤L*n →
      slabPower (referenceGibbs (W n s)) (harmonicMean (W n s) R (localSum44 u r (W n s)))≤D/R

include scale

theorem local44_vanish_of_mean (hl : 0<L) (mean : Mean44 (m:=m) p a L)
    {ι : Type} [Fintype ι] (u : ι → Pattern44) (r : ℕ) (K η : ℝ) (b : PatternFamily44 u r K)
    (odd : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ x,
      localSum44 u r (W n s) (slabReflection x)= -localSum44 u r (W n s) x) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      sourceRead ν 1 (ε n) (L*n) (η/n) (localSum44 u r (W n s)) else 0) atTop (𝓝 0) := by
  obtain ⟨D,dp,h⟩ := mean u r K b
  obtain ⟨C,cp,c⟩ := r14_short_reduction (fun _ : Bool × ι => localShape44) ν K L p hl.le
  apply fixed42_limit (flight_coupling_limits a scale).1 hl (C*(1+Real.sqrt D)) η
  filter_upwards [h,odd,eventually_gt_atTop 0] with n g o hn
  obtain ⟨s,z⟩ := o
  intro R hr rt
  rw [dif_pos s]
  have rp : 0<R := zero_lt_one.trans_le hr
  have f := Real.sqrt_le_sqrt (g s R hr rt)
  rw [Real.sqrt_div dp,div_eq_mul_inv] at f
  apply (c n (m n) (ε n) (η/n) R (a n) s (fun j => (u j.2).graph r j.1) hn hr rt
    (fun j => (b.2 n (m n) j.2 j.1).1) (fun j => (b.2 n (m n) j.2 j.1).2) z).trans
  rw [mul_assoc C,rate42]
  apply mul_le_mul_of_nonneg_left _ cp
  have e : 0≤Real.sqrt (ε n)+R*(ε n+Real.sqrt (1/((n:ℝ)+1))+|η/(n:ℝ)|) := by
    have := a n
    positivity
  unfold localSum44 at f
  linarith only [f,mul_nonneg (Real.sqrt_nonneg D) e,show 0≤(Real.sqrt R)⁻¹ by positivity]

def integrand44 (L η : ℝ) (A : ∀ n,MatRoot n → Sqₙ n) (n : ℕ) (t : ℝ) :=
  if s : 3*ε n<ν^4 then portPhase (η/n) t*
    sourceRead ν 1 (ε n) (L*n) (η/n) (output44 (W n s) (A n (W n s)) t) else 0

theorem point44_of_mean (hl : 0<L) (mean : Mean44 (m:=m) p a L) {η : ℝ}
    {A : ∀ n,MatRoot n → Sqₙ n} (approx : LocalApprox44 p a L η A) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun n => integrand44 p a L η A n t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨ι,k,u,r,K,b,w⟩ := approx t ht _ (half_pos hd)
  letI := k
  have v := local44_vanish_of_mean p a scale hl mean u r K η b
    (w.mono fun n e => ⟨e.choose,e.choose_spec.1⟩)
  filter_upwards [w,Metric.tendsto_nhds.mp v _ (half_pos hd)] with n h l
  obtain ⟨s,o,_,_,g⟩ := h
  rw [dif_pos s,dist_zero_right] at l
  rw [integrand44,dif_pos s,dist_zero_right,norm_mul,port_phase_unit,one_mul]
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add g l).trans_eq (add_halves δ))

end
end SlabHeat3D.EulerSum
