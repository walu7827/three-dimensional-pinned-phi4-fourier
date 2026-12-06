import SlabHeat3D.Triple213Contact
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

variable {k : ℕ}
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+5:ℕ):ℝ)+1)^4)≤1/10)
variable {C D : ℝ}
variable {x d : ℝ → (Site n M → ComplexSlots (SlabCoord (Site n M)) k)}
local notation "read" => timeRead213 p a s
local notation "Mat" => Matrix I I ℝ
local notation "Rows" => Matrix I J ℝ

private theorem contact_split213 (B₀ F G₀ F₀ : Mat) (H L : Rows) :
    contactMap213 (k:=k) B₀ F G₀ H-contactMap213 B₀ F₀ G₀ L=
      contactMap213 B₀ (F-F₀) G₀ H+contactMap213 B₀ F₀ G₀ (H-L) := by
  apply ContinuousLinearMap.ext
  intro z
  change symMap196 (contact196 B₀ F G₀ H z)-symMap196 (contact196 B₀ F₀ G₀ L z)=
    symMap196 (contact196 B₀ (F-F₀) G₀ H z)+symMap196 (contact196 B₀ F₀ G₀ (H-L) z)
  rw [←map_sub,←map_add]
  apply congrArg
  funext v
  simp only [contact196,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    attachLeg,Matrix.sub_apply,Complex.ofReal_sub,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Remove the two cutoffs before integrating over the outer propagation
time. The second read remains exact throughout the comparison. -/
theorem contact_error213 (hn : 0<n) (hb : 0<B) (small : budget)
    (dp : 0≤D) (h : tails213 B D x d) {t δ : ℝ} (ht : 0≤t) (b c : Bool)
    {F : Mat} {L : Rows} (hf : ‖F‖≤readingScale ν^2+1)
    (ef : ‖freshMatrix192 U t b-F‖≤δ)
    (u : ‖Matrix.of (initialReading U t)‖≤C)
    (v : ‖Matrix.of (initialReading U t)-oldRow192 U L‖≤δ) :
    ‖read hn hb.le h.1 (contactMap213 U (freshMatrix192 U t b) (freshMatrix192 U t c)
      (Matrix.of (initialReading U t)))-
      read hn hb.le h.1 (contactMap213 U F (freshMatrix192 U t c) (oldRow192 U L))‖≤
      δ*(testCost213 B D k*readingScale ν^4*(C+(readingScale ν^2+1))) := by
  let P := read hn hb.le h.1
  let J₀ := freshMatrix192 U t c
  have g := fresh_norm196 (n:=n) (M:=M) p a s ht c
  have z (F₁ : Mat) (H : Rows) {f l : ℝ} (i : ‖F₁‖≤f) (j : ‖H‖≤l) :
      ‖P (contactMap213 U F₁ J₀ H)‖≤testCost213 B D k*(readingScale ν^2*(f*readingScale ν^2*l)) := by
    have fp := (norm_nonneg _).trans i
    have lp := (norm_nonneg _).trans j
    apply time_bound213 p a s hn hb.le small dp h _ (by positivity)
    intro w
    refine (sym_layer_size (contact196 U F₁ J₀ H w)).trans
      ((contact_size196 p a s F₁ J₀ H w).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul i g (norm_nonneg _) fp) j (norm_nonneg _) (by positivity))
      (sq_nonneg _)) (stack_pos194 _)
  rw [←map_sub,contact_split213,map_add]
  exact (norm_add_le _ _).trans ((add_le_add (z _ _ ef u) (z _ _ hf v)).trans_eq (by ring))

end
end SlabHeat3D.EulerSum
