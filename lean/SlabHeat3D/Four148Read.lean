import SlabHeat3D.Four148Bound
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

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

local notation "Quad" => J → J → ℂ

variable (r : ℕ)

def mixedRead148 (V : Root) (ν ε L T ξ : ℝ) (A : Quad) :=
  let μ := gibbs n M ν 1 ε
  sourceRead ν 1 ε T ξ
    (piece148 V μ (raw148 V (Matrix.of A) L T ξ) (connected148 V μ r))

theorem mixedRead148_sum (hn : 0<n) {T : ℝ} (ht : 0≤T) (L ξ : ℝ) (A : Quad) :
    mixedRead148 r U ν ε L T ξ A=
      ∑ b,collect148 (raw148 U (Matrix.of A) L T ξ) (connected148 U G r) 2 b*
        sourceRead ν 1 ε T ξ (fun x => (energyAppell U G b x:ℂ)) := by
  let X := collect148 (raw148 U (Matrix.of A) L T ξ) (connected148 U G r) 2
  have e : energyAppellTensor U G X=∑ b,X b • (fun x => (energyAppell U G b x:ℂ)) := by
    funext x
    simp only [energyAppellTensor,sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change sourceRead ν 1 ε T ξ (energyAppellTensor U G X)=_
  rw [e]
  exact (oscillatory_reads (M:=M) p a hn ht ξ (k:=2)).sum _ _
    (fun b => energy_appell_subset_poly U G b univ (by simp))

theorem mixedRead148_bound (hn : 0<n) {B d L C : ℝ} (hb : 0≤B) (l : 0≤L) (u : L≤B*n)
    (c : 0<C) (decay : ∀ t ∈ Icc (0:ℝ) (B*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (hr : r=2 ∨ r=3)
    {A : Quad} (k : 0≤d) (h : PairBound A d) (ξ : ℝ) :
    ‖mixedRead148 r U ν ε L (B*n) ξ A‖≤
      Real.sqrt B*(Real.sqrt (returnGramCost ν*2)*(ε*fourCost148 ν C d r*13)) := by
  have m := source_read_bound (M:=M) p zero_le_one a hn ξ (l.trans u)
    (temperate_complex_mem p zero_le_one a (energy_tensor_growth U G
      (collect148 (raw148 U (Matrix.of A) L (B*n) ξ) (connected148 U G r) 2)))
  have q : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  exact m.trans (mul_le_mul q (r17_mixed148 p a s (A:=Matrix.of A) k h l c decay hr ξ).2
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem mixedMeas148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (L : ℝ)
    {A : ℝ → Quad} (m : ∀ i j,Measurable (fun η => A η i j)) :
    Measurable (fun η : ℝ => mixedRead148 r U ν ε L T (η/n) (A η)) := by
  simp_rw [mixedRead148_sum p a s r hn ht]
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul ?_
    (fixed42_measurable p a T (Complex.continuous_ofReal.comp (energy_appell_growth U G b).1.continuous))
  unfold collect148
  refine Finset.measurable_fun_sum _ fun t _ => Finset.measurable_fun_sum _ fun u _ => ?_
  by_cases h : u ∘ retain148 t=b
  · simp only [h,if_true]
    exact measurable_const.mul (rawMeas148 U m L T u)
  · simp only [h,if_false]
    exact measurable_const

theorem mixedLinear148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (L ξ : ℝ) (z : ℂ) (A B : Quad) :
    mixedRead148 r U ν ε L T ξ (z • A+B)=
      z*mixedRead148 r U ν ε L T ξ A+mixedRead148 r U ν ε L T ξ B := by
  simp only [mixedRead148_sum p a s r hn ht,collect148,rawLinear148,mul_sum,←sum_add_distrib,sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> ring

def mixedMap148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (L ξ : ℝ) : Quad →ₗ[ℂ] ℂ :=
  { toFun := mixedRead148 r U ν ε L T ξ
    map_add' := fun A B => by
      simpa only [one_smul,one_mul] using mixedLinear148 p a s r hn ht L ξ 1 A B
    map_smul' := fun z A => by
      have h := mixedLinear148 (M:=M) p a s r hn ht L ξ 1 0 0
      simp only [one_smul,add_zero,one_mul] at h
      have e : mixedRead148 r U ν ε L T ξ 0=0 := by linear_combination -h
      simpa only [add_zero,e,smul_eq_mul,RingHom.id_apply] using
        mixedLinear148 p a s r hn ht L ξ z A 0 }

end
end SlabHeat3D.EulerSum
