import SlabHeat3D.SiteCross
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def positiveTimes := (volume : Measure ℝ).restrict (Ioi 0)
def outerTimes := positiveTimes.prod positiveTimes

theorem sum_integral_norm {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    (z : ι → Ω → ℂ) (i : ∀ a, Integrable (z a) μ) :
    (∫ t, ‖∑ a, z a t‖ ∂μ)≤∑ a, ∫ t, ‖z a t‖ ∂μ := by
  have k := integrable_finset_sum univ (fun a _ => (i a).norm)
  apply (integral_mono (integrable_finset_sum univ (fun a _ => i a)).norm k
    (fun t => norm_sum_le _ _)).trans_eq
  exact integral_finset_sum _ (fun a _ => (i a).norm)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def timeCross (A B X Y : ι → ι → ℝ) (F H : ℝ → ι → κ → ℝ)
    (V W : κ → κ → ℂ) (r s l k ξ : ℝ) (z : ℝ × ℝ) :=
  siteCross A B X Y (fun i j => portEntry F V r s ξ i j z.1)
    (fun i j => portEntry H W l k ξ i j z.2)

theorem time_cross_expand (A B X Y : ι → ι → ℝ) (F H : ℝ → ι → κ → ℝ)
    (V W : κ → κ → ℂ) (r s l k ξ : ℝ) (z : ℝ × ℝ) :
    timeCross A B X Y F H V W r s l k ξ z=
      ∑ i, ∑ j, portEntry F V r s ξ i j z.1*
        portTest H W l k ξ (leftTest A Y i j) (rightTest B X i j) z.2 := by
  rw [timeCross,site_cross_pair]
  simp only [port_test_expand]

variable {F H : ℝ → ι → κ → ℝ} {V W : κ → κ → ℂ} {C D r s l k : ℝ}

/-- Integrate the norm after summing the receiver indices. Taking the
absolute value earlier would discard the bilinear estimate. -/
theorem time_cross_bound (f : TraceBound F C) (h : TraceBound H D)
    (v : PairBound V 1) (w : PairBound W 1) (hr : 0≤r) (hs : 0≤s) (hl : 0≤l) (hk : 0≤k)
    (ξ : ℝ) (A B X Y : ι → ι → ℝ) :
    let Z := timeCross A B X Y F H V W r s l k ξ
    Integrable Z outerTimes ∧ (∫ z, Z z ∂outerTimes)=
      siteCross A B X Y (portKernel F V r s ξ) (portKernel H W l k ξ) ∧
      (∫ z, ‖Z z‖ ∂outerTimes)≤C*D*(∑ i, ∑ j, crossCost A B X Y i j) := by
  intro Z
  let P := portEntry F V r s ξ
  let Q := fun i j => portTest H W l k ξ (leftTest A Y i j) (rightTest B X i j)
  let R := fun i j (z : ℝ × ℝ) => P i j z.1*Q i j z.2
  have a (i j) := f.entry_bound v hr hs ξ i j
  have b (i j) := h.test_bound w hl hk ξ (leftTest A Y i j) (rightTest B X i j)
  have int (i j) : Integrable (R i j) outerTimes := (a i j).1.mul_prod (b i j).1
  have row (i) : Integrable (fun z => ∑ j, R i j z) outerTimes :=
    integrable_finset_sum _ fun j _ => int i j
  have eq : Z=fun z => ∑ i, ∑ j, R i j z := funext (fun z => time_cross_expand A B X Y F H V W r s l k ξ z)
  rw [eq]
  refine ⟨integrable_finset_sum _ (fun i _ => row i),?_,?_⟩
  · rw [integral_finset_sum _ (fun i _ => row i),site_cross_pair]
    apply sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => int i j)]
    apply sum_congr rfl
    intro j _
    rw [h.kernel_test w hl hk]
    exact integral_prod_mul (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (ν := (volume : Measure ℝ).restrict (Ioi 0)) (P i j) (Q i j)
  apply (sum_integral_norm _ row).trans
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply (sum_integral_norm _ (int i)).trans
  apply sum_le_sum
  intro j _
  have e : (∫ z, ‖R i j z‖ ∂outerTimes)=
      (∫ t in Ioi (0:ℝ), ‖P i j t‖)*(∫ t in Ioi (0:ℝ), ‖Q i j t‖) := by
    simp only [R,norm_mul,outerTimes,positiveTimes]
    exact integral_prod_mul (fun t => ‖P i j t‖) (fun t => ‖Q i j t‖)
  rw [e]
  apply (mul_le_mul (a i j).2 (b i j).2 (integral_nonneg (fun _ => norm_nonneg _)) f.nonneg).trans_eq
  unfold leftTest rightTest crossCost
  rw [real_length,real_length]
  ring

end
end SlabHeat3D
