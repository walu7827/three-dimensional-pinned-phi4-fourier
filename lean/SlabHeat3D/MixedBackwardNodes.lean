import SlabHeat3D.Return44FixedWindow
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

open Matrix

/-- R14 (121). Extract the quadratic coefficient on the fixed nodes 0 through 26. -/
def secondNodes := vandermonde (fun i : Fin 27 => (i.val : ℝ))

def secondNodeCost := ∑ i,|secondNodes⁻¹ 2 i|

theorem second_node_cost_nonneg : 0≤secondNodeCost := sum_nonneg fun _ _ => abs_nonneg _

theorem second_coefficient_bound (v : Fin 27 → ℝ) {D : ℝ}
    (h : ∀ i,|(secondNodes *ᵥ v) i|≤D) : |v 2|≤secondNodeCost*D := by
  have det : IsUnit secondNodes.det := by
    apply isUnit_iff_ne_zero.mpr
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j e
    exact Fin.ext (Nat.cast_injective (R:=ℝ) e)
  have eq : secondNodes⁻¹ *ᵥ (secondNodes *ᵥ v)=v := by
    rw [mulVec_mulVec,nonsing_inv_mul _ det,one_mulVec]
  rw [←congrFun eq 2,secondNodeCost,sum_mul]
  change |∑ i,secondNodes⁻¹ 2 i*(secondNodes *ᵥ v) i|≤_
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

def secondTaylor (f : ℝ → ℝ) (h : ℝ) (j : Fin 27) :=
  (j.val.factorial:ℝ)⁻¹*h^j.val*iteratedDerivWithin j.val f (Icc 0 (26*h)) 0

theorem second_taylor_value (f : ℝ → ℝ) (h : ℝ) (i : Fin 27) :
    (secondNodes *ᵥ secondTaylor f h) i=taylorWithinEval f 26 (Icc 0 (26*h)) 0 (i.val*h) := by
  rw [taylor_within_apply,←Fin.sum_univ_eq_sum_range]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl; intro j _
  simp only [secondNodes,vandermonde_apply,secondTaylor,sub_zero,smul_eq_mul,mul_pow]
  ring

theorem node_quadratic_value {f : ℝ → ℝ} (hf : ContDiff ℝ 27 f) {h : ℝ} (hh : 0<h) :
    secondTaylor f h 2=(2:ℝ)⁻¹*h^2*iteratedDeriv 2 f 0 := by
  have p : 0<26*h := by positivity
  have d : ContDiffAt ℝ (↑(2:ℕ)) f 0 := (hf.of_le (by norm_num)).contDiffAt
  change (Nat.factorial 2:ℝ)⁻¹*h^2*iteratedDerivWithin 2 f (Icc 0 (26*h)) 0=_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc p) d (left_mem_Icc.mpr p.le)]
  norm_num [Nat.factorial]

theorem second_node_mem {h : ℝ} (hh : 0<h) (i : Fin 27) :
    (i.val:ℝ)*h ∈ Icc (0:ℝ) (26*h) := by
  have p : i.val≤26 := by omega
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast p) hh.le⟩

/-- Taylor on the entire backward window, including the endpoint
at zero. The twenty-seventh derivative is bounded only on this window. -/
theorem second_node_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 27 f) {h : ℝ} (hh : 0<h)
    {D : ℝ} (hd : 0≤D) (hD : ∀ s ∈ Icc (0:ℝ) (26*h),|iteratedDeriv 27 f s|≤D)
    (i : Fin 27) :
    |f (i.val*h)-(secondNodes *ᵥ secondTaylor f h) i|≤D*(26*h)^27 := by
  have p : 0<26*h := by positivity
  have w := second_node_mem hh i
  have h' : ContDiff ℝ (↑(26:ℕ)+1) f := by norm_num; exact hf
  have g := taylor_mean_remainder_bound (n:=26) (C:=D) p.le h'.contDiffOn w
    (by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc p) (by
        norm_num; exact hf.contDiffAt) hy,Real.norm_eq_abs]
      exact hD y hy)
  rw [Real.norm_eq_abs,sub_zero] at g
  rw [second_taylor_value]
  apply g.trans
  apply (div_le_self (by positivity) (by norm_num [Nat.factorial])).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.1 w.2 _) hd

theorem second_interpolation {f : ℝ → ℝ} (hf : ContDiff ℝ 27 f) {h : ℝ} (hh : 0<h)
    {D F : ℝ} (hd : 0≤D) (hD : ∀ s ∈ Icc (0:ℝ) (26*h),|iteratedDeriv 27 f s|≤D)
    (values : ∀ i : Fin 27,|f (i.val*h)|≤F) :
    h^2*|iteratedDeriv 2 f 0|≤2*secondNodeCost*(F+D*(26*h)^27) := by
  have e : h^2*|iteratedDeriv 2 f 0|=2*|secondTaylor f h 2| := by
    rw [node_quadratic_value hf hh,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)⁻¹*h^2)]
    ring
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply second_coefficient_bound
  intro i
  have r := second_node_remainder hf hh hd hD i
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp r).2,(abs_le.mp (values i)).1],
    by linarith [(abs_le.mp r).1,(abs_le.mp (values i)).2]⟩)

end
end SlabHeat3D.EulerSum
