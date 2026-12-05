import SlabHeat3D.AppellFrequencyRead
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

/-- The two time domains in R13 (111) are Ioi 0 and Ioc 0 T.
Any fixed normalization, such as 1/n, is included in the time coefficient. -/
def frequencyInput (n M : ℕ) [NeZero M] (s : Set ℝ)
    (v : ℝ → ComplexSlots (SlabCoord (Site n M)) 2) (η : ℝ) :
    ComplexSlots (SlabCoord (Site n M)) 2 :=
  fun i => ∫ t in s,portPhase (η/n) t*v t i

theorem late_frequency_input (hn : 0<n) {B : ℝ} {b : ℝ → ℂ} (hb : Integrable b)
    (kernel : ∀ a,B≤a → (∫ η : ℝ,portPhase η a*b η)=0)
    {s : Set ℝ} (ms : MeasurableSet s) (nonneg : ∀ t ∈ s,0≤t)
    {v : ℝ → ComplexSlots J 2} (hv : ∀ i,IntegrableOn (fun t => v t i) s) (i) :
    LatePhaseZero b n (B*n) (fun η => frequencyInput n M s v η i) := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  have h : LatePhaseZero b n (B*n) (fun _ => 1) := by
    refine ⟨by simpa using hb,fun t ht => ?_⟩
    have e (η : ℝ) : portPhase (η/n) t=portPhase η (t/n) := by
      rw [portPhase,portPhase,div_mul_eq_mul_div,mul_div_assoc]
    simp_rw [e,mul_one]
    exact kernel _ ((le_div_iff₀ p).mpr ht)
  have a := h.delay ((ae_restrict_mem ms).mono nonneg) (hv i)
  simpa only [frequencyInput,mul_one] using a

theorem iteration_cost_mono {c C ε a d z y : ℝ} (R : ℕ → ℝ) (k : ℕ)
    (he : 0≤ε) (ha : 0≤a) (hd : 0≤d) (le : z≤y) :
    iterationCost c C ε R a d z k ≤ iterationCost c C ε R a d y k := by
  have lp := later_product_nonneg R
  have step (i : ℕ) :
      ε^i*(meanCost c R d z (i+1)+remainderCost c C ε R a d z (i+1))≤
      ε^i*(meanCost c R d y (i+1)+remainderCost c C ε R a d y (i+1)) := by
    have p := lp (i+1)
    have q := lp (i+1+1)
    unfold meanCost remainderCost layerFactor
    gcongr
  unfold iterationCost
  apply add_le_add (add_le_add _ (sum_le_sum fun i _ => step i))
  · have p := lp k
    unfold lastCost layerFactor
    gcongr
  · unfold initialCost layerFactor
    gcongr

end
end SlabHeat3D
