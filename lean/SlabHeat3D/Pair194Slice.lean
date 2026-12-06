import SlabHeat3D.Pair194Energy
import SlabHeat3D.Pair194Estimate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J k
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "γ" => gibbs n M ν 1 ε

local notation "Y" => ComplexSlots J (k+1)
local notation "Δ" => cov194 U γ-1

theorem full194 {K : X} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    pairAction194 U γ K=partial194 Δ univ K := by
  funext x
  rw [normalized194 p a U hk]
  have e : (1:G)+Δ=cov194 U γ := by abel
  have m (y : Fin k → J) : mask194 Δ univ x y=tensorEntry (cov194 U γ) x y := by
    simp only [mask194,Finset.mem_univ,if_true,tensorEntry]
    exact congrArg (fun A : G => tensorEntry A x y) e
  simp only [partial194,m]

/-- The differentiated leg is contracted with C. On the k remaining
labels this is exactly the all-pair part of the normalized Appell Gram. -/
def slicedPair194 (B : Mat) (μ : Measure (Phase n M)) (h : Fin (k+1)) (K : Y)
    (x : Fin (k+1) → J) :=
  pairAction194 B μ (fun y => driftLeg B h K (insertLeg h (x h) y)) (x ∘ h.succAbove)

theorem omitted194 (h : Fin (k+1)) {K : Y} (hk : ∀ σ y,K (slotPerm σ y)=K y) :
    slicedPair194 U γ h K=partial194 Δ (univ.erase h) (driftLeg U h K) := by
  funext x
  have sym : ∀ σ y,driftLeg U h K (insertLeg h (x h) (slotPerm σ y))=
      driftLeg U h K (insertLeg h (x h) y) := by
    intro σ y
    simp only [drift_insert U h hk]
    exact sum_congr rfl fun r _ => congrArg (_ * ·) (complex_slice_symmetry hk r σ y)
  have e (z : J) (y : Fin k → J) :
      mask194 Δ (univ.erase h) x (insertLeg h z y)=
        (if x h=z then 1 else 0)*tensorEntry (cov194 U γ) (x ∘ h.succAbove) y := by
    rw [mask194,Fin.prod_univ_succAbove _ h]
    simp [Matrix.one_apply,insert_same,insert_other,Fin.succAbove_ne,tensorEntry]
  rw [slicedPair194,normalized194 p a U sym,partial194,
    ←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),Fintype.sum_prod_type]
  change _=∑ z,∑ y,(mask194 Δ (univ.erase h) x (insertLeg h z y):ℂ)*
    driftLeg U h K (insertLeg h z y)
  simp [e,apply_ite Complex.ofReal,ite_mul]

end
end SlabHeat3D.EulerSum
