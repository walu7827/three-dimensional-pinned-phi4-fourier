import SlabHeat3D.AppellRatio
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

local notation "Ph" => Phase n M

local notation "Six" => Fin 6 → J
local notation "Legs" => Finset (Fin 6)

abbrev External148 (k : ℕ) := ↥(powersetCard k (univ : Legs))

def retain148 {k : ℕ} (b : External148 k) : Fin k ↪ Fin 6 :=
  (b.val.orderEmbOfFin (mem_powersetCard.mp b.property).2).toEmbedding

/-- Collect coefficients by the surviving ordered legs. The sum over
the original labels permits repeated coordinates and arbitrary complex K. -/
def collect148 (K : ComplexSlots J 6) (d : Six → Legs → ℝ) (k : ℕ) : ComplexSlots J k :=
  fun v => ∑ b : External148 k,∑ u : Six,
    if u ∘ retain148 b=v then (d u (univ \ b.val):ℂ)*K u else 0

theorem collect148_test (V : Root) (μ : Measure Ph) [IsProbabilityMeasure μ]
    (K : ComplexSlots J 6) (d : Six → Legs → ℝ) (k : ℕ) (x : Ph) :
    energyAppellTensor V μ (collect148 K d k) x=
      ∑ u : Six,((∑ b ∈ powersetCard k univ,
        appellCoefficient μ (fun i y => energyChart V y (u i)) b x*d u (univ \ b):ℝ):ℂ)*K u := by
  let F := fun (u : Six) i y => energyChart V y (u i)
  have e (b : External148 k) (u : Six) :
      energyAppell V μ (u ∘ retain148 b) x=appellCoefficient μ (F u) b.val x := by
    have q := appell_map μ (F u) (retain148 b) univ x
    rw [show univ.map (retain148 b)=b.val from map_orderEmbOfFin_univ _ _] at q
    exact q.symm
  unfold energyAppellTensor collect148
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ b : External148 k,
    (∑ v,∑ u : Six,(energyAppell V μ v x:ℂ)*
      (if u ∘ retain148 b=v then (d u (univ \ b.val):ℂ)*K u else 0))=
    ∑ u : Six,(energyAppell V μ (u ∘ retain148 b) x:ℂ)*(d u (univ \ b.val)*K u) by
      intro b
      rw [sum_comm]
      simp only [mul_ite,mul_zero,sum_ite_eq,Finset.mem_univ,if_true] ]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [←sum_attach (powersetCard k (univ : Legs))]
  simp only [e,F,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc,attach_eq_univ]

end
end SlabHeat3D.EulerSum
