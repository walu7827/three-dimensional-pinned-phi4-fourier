import SlabHeat3D.Local215Board
import SlabHeat3D.Read192Box
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ

/-- A single signed representative, without normal wrap. -/
def stepAt215 (i j : I) : RelativeStep :=
  ((j.1.val:ℤ)-i.1.val,(j.2.1-i.2.1).valMinAbs,(j.2.2-i.2.2).valMinAbs)

def steps215 (n M : ℕ) [NeZero M] : Finset RelativeStep :=
  univ.biUnion fun i : Site n M => univ.image (stepAt215 i)

theorem move215 (i j : I) : shift192 n M (stepAt215 i j) i=j := by
  change i+wrapStep n M _=j
  apply Prod.ext
  · change i.1+(((j.1.val:ℤ)-i.1.val : ℤ) : Fin (n+1))=j.1
    simp
  · apply Prod.ext <;> simp [stepAt215,wrapStep,ZMod.coe_valMinAbs]

/-- Coefficients outside the open slab and duplicate periodic representatives
are zero. This mask is independent of the time on the remaining harmonic row. -/
def weight215 (A : G) (b c : Bool) (i : I) (u : RelativeStep) :=
  let j := shift192 n M u i
  if stepAt215 i j=u then A (energyIndex b i) (energyIndex c j) else 0

theorem expand215 (A : G) (b c : Bool) (i : I) (f : I → ℝ) :
    (∑ j,A (energyIndex b i) (energyIndex c j)*f j)=
      ∑ u ∈ steps215 n M,weight215 A b c i u*f (shift192 n M u i) := by
  have inj : Function.Injective (stepAt215 i) := fun j k h => by
    rw [←move215 i j,h,move215]
  have sub : Finset.univ.image (stepAt215 i) ⊆ steps215 n M := fun u hu =>
    mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  rw [←sum_subset sub,sum_image inj.injOn]
  · simp only [weight215,move215,if_true]
  · intro u _ hu
    have ne : stepAt215 i (shift192 n M u i)≠u :=
      fun h => hu (Finset.mem_image.mpr ⟨_,mem_univ _,h⟩)
    simp [weight215,ne]

def tail215 (t : ℝ) (u : RelativeStep) :=
  Real.exp (-t*((u.1.natAbs:ℝ)+u.2.1.natAbs+u.2.2.natAbs))

theorem weight_bound215 {t L : ℝ} {A : G} (h : both215 distance215 t A L)
    (b c : Bool) (i : I) (u : RelativeStep) :
    |weight215 A b c i u|≤L*tail215 t u := by
  unfold weight215
  dsimp only
  split
  next e =>
    have w := h.entry (energyIndex b i) (energyIndex c (shift192 n M u i))
    conv_rhs => rw [←e]
    cases b <;> cases c <;>
      simpa [distance215,site192,energyIndex,slabDistance,slabSteps,tail215,stepAt215] using w
  next => rw [abs_zero]; exact mul_nonneg h.1 (Real.exp_pos _).le

/-- One summable majorant on ℤ³ works simultaneously for all the finite boards. -/
theorem summable215 {t : ℝ} (tp : 0<t) : Summable (tail215 t) := by
  let q := Real.exp (-t)
  have qp : 0<q := Real.exp_pos _
  have qt : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos tp)
  let f := fun i : ℤ => q^i.natAbs
  have a := hasSum_geometric_of_lt_one qp.le qt
  have b : Summable f := by
    apply HasSum.summable
    apply (a.int_rec (a.mul_right q)).congr_fun
    intro m
    cases m with
    | ofNat n => rfl
    | negSucc n => exact (pow_succ q n).symm
  have pos : ∀ i,0≤f i := fun _ => pow_nonneg qp.le _
  have c := b.mul_of_nonneg (b.mul_of_nonneg b pos pos) pos
    (fun i => mul_nonneg (pos i.1) (pos i.2))
  exact c.congr fun u => by
    simp only [tail215,mul_add,Real.exp_add]
    simp only [mul_comm (-t),Real.exp_nat_mul,f,q,mul_assoc]

end
end SlabHeat3D.EulerSum
