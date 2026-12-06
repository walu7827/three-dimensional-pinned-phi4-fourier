import SlabHeat3D.Variance44Long
import SlabHeat3D.Return44BoundedInterval
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U

theorem source44_full (A : J → J → ℂ) (hn : 0<n) {T L : ℝ} (ht : 0≤T) (ξ : ℝ) :
    (∫ t in Ioc 0 L,portPhase ξ t*sourceRead ν 1 ε T ξ (output44 U A t)) =
      sourceRead ν 1 ε T ξ (energyAppellTensor U H (integrated44 U A L ξ)) :=
  ((output44_average p a s A L ξ).2 _ (oscillatory_reads p a hn ht ξ)).2

/-- Cut only the outer integral. The source still runs up to B n. -/
theorem source44_tail (A : J → J → ℂ) (hn : 0<n) {B L : ℝ} (hb : 0≤B)
    (l : 0≤L) (b : L≤B*n) (ξ : ℝ) :
    ‖read44 U ν ε (B*n) ξ A - sourceRead ν 1 ε (B*n) ξ
      (energyAppellTensor U H (integrated44 U A L ξ))‖ ≤
        Real.sqrt B * Real.sqrt (testPower ν 1 ε (tailTest44 U A L (B*n) ξ)) := by
  have ht := l.trans b
  rw [read44,source44_full p a s A hn ht ξ,
    ←source_read_sub p zero_le_one a hn ξ ht
      (temperate_complex_mem p zero_le_one a (energy_tensor_growth _ _ _))
      (temperate_complex_mem p zero_le_one a (energy_tensor_growth _ _ _)),
    variance44_chart p a s A l b ξ]
  refine (source_read_bound p zero_le_one a hn ξ ht
    (temperate_complex_mem p zero_le_one a (energy_tensor_growth _ _ _))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr (by nlinarith))

end
end SlabHeat3D.EulerSum
