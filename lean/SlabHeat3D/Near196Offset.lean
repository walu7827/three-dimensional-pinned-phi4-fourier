import SlabHeat3D.Near196Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "V" => slabVolume n M
local notation "Mat" => Matrix I I ℝ

local notation "P" => Equiv.Perm (Fin (k+3))
local notation "Y" => ComplexSlots J (k+3)

def offsetSize196 (A : Mat) (σ : P) (e : LegPair (k+3)) (K : Y) (b c : Bool) :=
  Real.sqrt n*(cLength (offset193 (0,0,0) A 0 ((pairLayout e).trans σ.symm) ![b,c] K)/Real.sqrt V)

theorem offset_bound196 {B η : ℝ} {f : Y →ₗ[ℂ] ℂ}
    (hf : ∀ K,bracket196 p a s B η K=f K ∧ ‖f K‖≤readCost196 B (k+3)*layerSize K)
    (σ : P) (e : LegPair (k+3)) (K : Y) :
    ‖(Real.sqrt n:ℂ)*term196 p a s B η σ e K‖≤markCost196 ν B k*
      (offsetSize196 U σ e K true false+offsetSize196 U σ e K false true) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (term_bound196 p a s hf σ e K) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [←timed_read_zero,←timed_read_zero,timed_read_perm,timed_read_perm]
  simp only [offsetSize196,same195]
  ring

theorem term_map196 {B η : ℝ} {f : Y →ₗ[ℂ] ℂ}
    (hf : ∀ K,bracket196 p a s B η K=f K ∧ ‖f K‖≤readCost196 B (k+3)*layerSize K)
    (σ : P) (e : LegPair (k+3)) :
    ∃ g : Y →ₗ[ℂ] ℂ,∀ x,term196 p a s B η σ e x=g x := by
  exact ⟨f.comp ((markMap196 U e).comp (permMap196 σ)),fun _ => (hf _).1⟩

end
end SlabHeat3D.EulerSum
