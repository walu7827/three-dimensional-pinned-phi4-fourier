import SlabHeat3D.Read193Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- R20 (177), both marked legs old. All three new legs are
available at time t for the stationary path estimate (167). -/
theorem inherited_read_identity193 (σ : Sh) (B : Mat) (t h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) (j : I) :
    (fun v => read193 σ B h (skipMark (skipMark (skipMark e))) c
      (propagateSlots B t (rawRise B⁻¹ K)) (v,j))=
      ∑ i,attachThree (oneCoefficientFlow B t (energyPositionRow B⁻¹ i))
        (inheritedTail193 σ B t h e c K i j) := by
  rw [rawRise,propagate_sum,timed_read_sum193]
  apply sum_congr rfl; intro i _
  rw [propagate_three]
  unfold attachThree
  rw [timed_read_attach193,timed_read_attach193,timed_read_attach193]
  have eq : (fun v => read193 σ B h e c (propagateSlots B t (complexMomentumSlice K i)) (v,j))=
      inheritedTail193 σ B t h e c K i j := by
    funext v
    rw [timed_read_propagate193]
    simp only [inheritedTail193,timed_read_momentum193]
  rw [eq]

theorem inherited_cont193 (σ : Sh) (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (i j : I) (v : Fin d → J) :
    Continuous (fun t => inheritedTail193 σ B t h e c K i j v) := by
  have a := coefficient_cont B
  unfold inheritedTail193 propagateSlots tensorEntry read193 readWeight193 readingRowAt
  fun_prop

theorem inherited_mass193 (σ : Sh) {t : ℝ} (ht : 0≤t) (h : ℝ) (e : MarkLayout k d)
    (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    (∑ i,∑ j,cMass (inheritedTail193 σ U t h e c K i j))≤
      cMass (read193 σ U (t+h) (skipMark e) c K) := by
  let f := read193 σ U (t+h) (skipMark e) c K
  calc
    _ ≤ ∑ i : I,∑ j : I,∑ v,‖f (slotCons (.inr i) v,j)‖^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        propagate_contract hν hg he hs ht (fun v => f (slotCons (.inr i) v,j))
    _ ≤ ∑ x : J,∑ j : I,∑ v,‖f (slotCons x v,j)‖^2 := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (by positivity)
    _ = cMass f := by
      rw [cMass,Fintype.sum_prod_type,sum_slot_head]
      exact sum_congr rfl fun _ _ => sum_comm

def inheritedSignal193 (σ : Sh) (B : Mat) (w : ℝ → ℂ) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (z : (Fin d → J) × I) (i : I) (t : ℝ) :=
  w t*inheritedTail193 σ B t h e c K i z.2 z.1

theorem inherited_signal_mem193 (σ : Sh) (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1))
    (z : (Fin d → J) × I) (i : I) :
    MemLp (inheritedSignal193 σ B w h e c K z i) 2 μ :=
  weighted_cont_mem hw (inherited_cont193 σ B h e c K i z.2 z.1)

theorem inherited_signal_mass193 (σ : Sh) (B : Mat) (w : ℝ → ℂ) (t h : ℝ)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    (∑ z,cMass (fun i => inheritedSignal193 σ B w h e c K z i t))=
      ‖w t‖^2*(∑ i,∑ j,cMass (inheritedTail193 σ B t h e c K i j)) := by
  simp only [cMass,inheritedSignal193,norm_mul,mul_pow]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  rw [Fintype.sum_prod_type,sum_comm]

theorem inherited_integral_identity193 (σ : Sh) (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    cMass (read193 σ B h (skipMark (skipMark (skipMark e))) c
      (layerIntegral B R w (rawRise B⁻¹ K)))=
      ∑ z,cMass (fun x => ∫ t,threeSignal B (inheritedSignal193 σ B w h e c K z) x t ∂μ) := by
  rw [read_three_mass]
  apply sum_congr rfl; intro z _
  congr 1; funext x
  rw [layer_read193 σ B hw]
  apply integral_congr_ae; filter_upwards with t
  have a := congrFun (inherited_read_identity193 σ B t h e c K z.2)
    (slotCons x.1 (slotCons x.2.1 (slotCons x.2.2 z.1)))
  simp only [sum_apply,attachThree,attachLeg,slot_head_cons,slot_tail_cons] at a
  rw [a,mul_sum]
  unfold threeSignal
  apply sum_congr rfl; intro i _
  simp only [initialThree,initialReading,inheritedSignal193,Complex.ofReal_mul]
  ring
end
end SlabHeat3D.EulerSum
