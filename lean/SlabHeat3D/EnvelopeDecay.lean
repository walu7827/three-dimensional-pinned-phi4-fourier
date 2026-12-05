import SlabHeat3D.EnvelopeSample
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap Interval
variable {n : ℕ}
local notation "W" => packetWidth n
local notation "L" => ((n:ℝ)+1)
variable (g : 𝓢(ℝ, ℂ))

theorem layer_sample_far (hn : 0<n) {d y : ℝ} (hd : 0<d) (hy : d*L≤|y|) :
    ‖layerSample g n y‖≤SchwartzMap.seminorm ℝ 2 0 g/d^2*(W/L)^2/Real.sqrt W := by
  have w := packet_width_pos hn
  rw [layer_sample_norm]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h := g.norm_pow_mul_le_seminorm ℝ 2 (y/W)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos w] at h
  have v := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hy w.le) 2)
    (norm_nonneg _)).trans h
  field_simp at v ⊢
  linarith

/-- Distance to every noncentral copy in a period with a fixed interior margin. -/
theorem wrap_distance {δ x : ℝ} (hx : |x|≤(1-δ)*L) {j : ℤ} (hj : j≠0) :
    δ*|(j:ℝ)| *L≤|x+L*j| := by
  have a : 1≤|(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| by have := abs_pos.mpr hj; omega)
  have p : 0≤L := by positivity
  have d : 0≤(1-δ)*L := (abs_nonneg _).trans hx
  have u := abs_sub (x+L*j) x
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg p] at u
  nlinarith only [hx,u,mul_nonneg d (sub_nonneg.mpr a)]

def periodSum (n : ℕ) (x : ℝ) : ℂ :=
  ∑' j : ℤ,layerSample g n (x+((n:ℝ)+1)*j)

theorem wrap_tail (hn : 0<n) {δ x : ℝ} (hd : 0<δ) (hx : |x|≤(1-δ)*L) :
    Summable (fun j : ℤ => layerSample g n (x+L*j)) ∧
    ‖periodSum g n x-layerSample g n x‖≤
      ((SchwartzMap.seminorm ℝ 2 0 g/δ^2)*(∑' j : ℤ,1/(j:ℝ)^2))*(W/L)^2/Real.sqrt W := by
  let f := fun j : ℤ => layerSample g n (x+L*j)
  let t := fun j : ℤ => if j=0 then 0 else f j
  let C := SchwartzMap.seminorm ℝ 2 0 g/δ^2*(W/L)^2/Real.sqrt W
  have s := (Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left C
  have bound (j : ℤ) : ‖t j‖≤C*(1/(j:ℝ)^2) := by
    by_cases hj : j=0
    · simp [t,hj]
    have p : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    simp only [t,if_neg hj,f]
    apply (layer_sample_far g hn (mul_pos hd p) (wrap_distance hx hj)).trans_eq
    unfold C
    rw [mul_pow,sq_abs]
    ring
  have st : Summable t := s.of_norm_bounded bound
  have sf : Summable f := by
    have a : Summable (fun j : ℤ => if j=0 then f 0 else 0) :=
      summable_of_ne_finset_zero (s:={0}) (by intro j hj; simp at hj; simp [hj])
    exact (a.add st).congr (by intro j; by_cases h : j=0 <;> simp [t,h])
  refine ⟨sf,?_⟩
  change ‖(∑' j,f j)-layerSample g n x‖≤_
  rw [sf.tsum_eq_add_tsum_ite 0,show f 0=layerSample g n x by simp [f],add_sub_cancel_left]
  apply ((norm_tsum_le_tsum_norm st.norm).trans (st.norm.tsum_le_tsum bound s)).trans_eq
  rw [tsum_mul_left]
  unfold C
  ring

end
end SlabHeat3D
