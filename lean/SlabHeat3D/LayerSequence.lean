import SlabHeat3D.RaisedPair
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

open Set

/-- The input of the first rise is the quadratic coefficient.
Layer l has degree 2l+2. The recursive index makes the rise by two explicit. -/
def layerPred : ℕ → ℕ
  | 0 => 1
  | j+1 => layerPred j+2

theorem layer_degree (j : ℕ) : layerPred j+1=2*j+2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layerPred]; omega

def layerY (B : Mat) (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (K : ComplexSlots J 2) :
    (j : ℕ) → ComplexSlots J (layerPred j+1)
  | 0 => K
  | j+1 => layerIntegral B (R j) (w j) (complexRaise B⁻¹ (layerY B R w K j))

def nextLayerX (B : Mat) (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (K : ComplexSlots J 2) (j : ℕ) :=
  complexRaise B⁻¹ (layerY B R w K j)

theorem layer_recursion (B : Mat) (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (K : ComplexSlots J 2)
    (j : ℕ) :
    layerY B R w K (j+1)=
      ∫ t in Icc (0:ℝ) (R j),w j t • NormedSpace.exp
        (t • harmonicOperator B (layerPred (j+1))) (nextLayerX B R w K j) := by
  rw [layerY]
  exact layer_exponential _ _ _ _

/-- R 0 is the first duration. The product P omits it. -/
def laterProduct (R : ℕ → ℝ) (j : ℕ) :=
  ∏ i ∈ range j,if i=0 then 1 else Real.sqrt (R i)

theorem later_product_one (R : ℕ → ℝ) : laterProduct R 1=1 := by simp [laterProduct]

theorem later_product_step (R : ℕ → ℝ) {j : ℕ} (hj : 0<j) :
    laterProduct R (j+1)=laterProduct R j*Real.sqrt (R j) := by
  rw [laterProduct,prod_range_succ,if_neg hj.ne',laterProduct]

theorem later_product_nonneg (R : ℕ → ℝ) (j : ℕ) : 0≤laterProduct R j :=
  prod_nonneg fun i _ => by split <;> positivity

/-- r is any positive lower bound for the later durations. This covers
the running minimum of (177) and the last duration of (183). -/
def layerWindows (R : ℕ → ℝ) (w : ℕ → ℝ → ℂ) (r : ℝ) (j : ℕ) : Prop :=
  ∀ i<j,0<R i ∧ MemLp (w i) 2 (volume.restrict (Icc (0:ℝ) (R i))) ∧
    (0 < i → r≤R i ∧ ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (R i)),‖w i t‖≤1)

theorem layer_windows_mono {R : ℕ → ℝ} {w : ℕ → ℝ → ℂ} {r : ℝ} {j l : ℕ}
    (h : layerWindows R w r j) (le : l≤j) : layerWindows R w r l :=
  fun i hi => h i (hi.trans_le le)

theorem time_size_le {R : ℝ} (hr : 0<R) {w : ℝ → ℂ}
    (hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) R)))
    (unit : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) R),‖w t‖≤1) :
    timeSize R w≤Real.sqrt R := Real.sqrt_le_sqrt (window_weight_cost hr hw unit)

end
end SlabHeat3D
