import SlabHeat3D.BareFrozenCommutator
import SlabHeat3D.SourceMirror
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "Quad" => J → J → ℂ

theorem polar_bulk_mirror (u : Fin (n+1) → ℂ) (f : Fn) (B ξ : ℝ) (i j : J) :
    bulkHessian W (packetHessian u f) B ξ (packetMirror i) (packetMirror j)=
      -bulkHessian W (packetHessian u f) B ξ i j := by
  have h (t : ℝ) : transportedHessian W (packetHessian u f) t (packetMirror i) (packetMirror j)=
      -transportedHessian W (packetHessian u f) t i j := by
    unfold transportedHessian cPair
    rw [←packetMirror.sum_comp,←sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [←packetMirror.sum_comp]
    simp only [energyColumn,coefficient_mirror p he s,packetHessian,packet_odd_mirror,
      mul_neg,neg_mul,sum_neg_distrib]
  simp only [bulkHessian,integratedHessian,bulkTimeHessian,h,mul_neg,integral_neg]

theorem polar_site_mirror (i : I) (a : J) :
    energyTestRow W (siteTestRow (mirrorSite i)) (packetMirror a)=
      energyTestRow W (siteTestRow i) a := by
  have h := inv_submatrix_equiv W mirrorSite mirrorSite
  rw [energy_root_mirror p zero_le_one he s] at h
  rw [position_row_entries,position_row_entries]
  cases a with
  | inl j => exact congrFun (congrFun h.symm i) j
  | inr _ => rfl

theorem polar_flow_mirror (t : ℝ) (i : I) (a : J) :
    oneCoefficientFlow W t (energyTestRow W (siteTestRow (mirrorSite i))) (packetMirror a)=
      oneCoefficientFlow W t (energyTestRow W (siteTestRow i)) a := by
  rw [←coefficient_entry_apply,←coefficient_entry_apply,←packetMirror.sum_comp]
  simp only [coefficient_mirror p he s,polar_site_mirror p he s]

theorem polar_momentum_mirror {A : Quad}
    (h : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) (i : I) (a : J) :
    flowedMomentumRow W A t (mirrorSite i) (packetMirror a)= -flowedMomentumRow W A t i a := by
  have e' (b : J) : A (.inr (mirrorSite i)) (packetMirror b)= -A (.inr i) b := h (.inr i) b
  unfold flowedMomentumRow
  rw [←packetMirror.sum_comp]
  simp only [coefficient_mirror p he s,e',mul_neg,sum_neg_distrib]

end
end SlabHeat3D
