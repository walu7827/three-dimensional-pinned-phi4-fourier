import SlabHeat3D.PolarDriftGap
import SlabHeat3D.PolarSymbolLimit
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

/-- The norm of a fixed solution polynomial can depend on its order.
Choose the spatial drift approximation after that norm. -/
theorem polar_spatial_choice (ν : ℝ) (K : ℕ → ℝ) (kp : ∀ j,0≤K j) :
    ∃ (r : ℕ → ℝ) (D : ℕ → SpatialPolynomial),
      (∀ j,0≤r j) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ j x i k,‖barePolarDrift ν x i k-slabSymbol (D j).terms x i k‖≤r j) ∧
      Tendsto (fun j => 2*K j*(Real.sqrt 2*(2*r j))) atTop (𝓝 0) := by
  let a := fun j : ℕ => 1/((j:ℝ)+1)
  let b := fun j => 2*K j*Real.sqrt 2*2
  let r := fun j => a j/(1+b j)
  have t : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (j) : 0≤b j := by have := kp j; unfold b; positivity
  have rp (j) : 0<r j := by have := h j; unfold r a; positivity
  have e (j) : r j+b j*r j=a j := by
    have v : 0<1+b j := by have := h j; positivity
    unfold r
    rw [←one_add_mul,mul_div_cancel₀ _ v.ne']
  have w (j) : 0≤b j*r j := mul_nonneg (h j) (rp j).le
  have c (x : PacketPoint) : barePolarDrift ν (0,x.2)=barePolarDrift ν x := rfl
  choose D v using fun j => spatial_density (fun x => barePolarDrift ν x)
    (fun i k => (polar_drift_cont ν).matrix_elem i k) c (rp j)
  refine ⟨r,D,fun j => (rp j).le,squeeze_zero (fun j => (rp j).le)
    (fun j => by linarith only [e j,w j]) t,v,?_⟩
  have u := squeeze_zero w (fun j => (le_add_of_nonneg_left (rp j).le).trans_eq (e j)) t
  exact u.congr (fun j => by unfold b; ring)

end
end SlabHeat3D
