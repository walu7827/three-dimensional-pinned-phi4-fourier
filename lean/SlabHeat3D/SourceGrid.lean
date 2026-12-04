import SlabHeat3D.BalanceDistance
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem source_grid_dual (f : Ω → ℝ) (hf : MemLp f 2 μ₀)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (w : ℕ → ℝ) (N : ℕ) :
    let b := fun t : ℝ≥0 => ∫ z, recordS t (X z)*f z ∂μ₀
    (∑ i ∈ Finset.range N, (2*w i*(b (u (i+1))-b (u i))-
        w i^2*((u (i+1):ℝ)-u i))) ≤ area M*‖hf.toLp f‖^2 := by
  intro b
  let D := area M
  let v := hf.toLp f
  let g := fun (p : Bool) (t : ℝ≥0) => ⟪balanceVector (M:=M) hν hg he hn p t,v⟫_ℝ
  let L := fun p => ∑ i ∈ Finset.range N, w i*(g p (u (i+1))-g p (u i))
  have q (t) : g true t+g false t=2*b t := balance_pair hν hg he hn t f hf
  have d : 0<D := by have hm := NeZero.pos M; unfold D area; positivity
  have h (p : Bool) :
      2*L p ≤ D*‖v‖^2+∑ i ∈ Finset.range N, w i^2*((u (i+1):ℝ)-u i) := by
    have a := grid_dual (balance_distance (M:=M) hν hg he hn p) u hu w N (D • v)
    have e : (∑ i ∈ Finset.range N, w i*
        (D*g p (u (i+1))-D*g p (u i)))=D*L p := by
      unfold L
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [real_inner_smul_right] at a
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,e] at a
    apply le_of_mul_le_mul_left _ d
    change 2*(D*L p)≤D^2*‖v‖^2+D*_ at a
    linarith
  have j : (∑ i ∈ Finset.range N, 2*w i*(b (u (i+1))-b (u i)))=L true+L false := by
    unfold L
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination -w i * q (u (i+1)) + w i * q (u i)
  rw [Finset.sum_sub_distrib,j]
  change _≤D*‖v‖^2
  linarith [h true,h false]


end
end SlabHeat3D
