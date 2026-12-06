import SlabHeat3D.ResponseSourceGap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
local notation "Quad" => J → J → ℂ
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "G" => gibbs n M ν 1 e
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

include p he hn in
theorem response_read_gap {a b : ℝ} (ha : 0≤a) (hab : a≤b)
    {f : Ph → ℂ} (hf : MemLp f 2 G) :
    ‖sourceRead ν 1 e b 0 f-sourceRead ν 1 e a 0 f‖≤
      Real.sqrt ((b-a)/((n:ℝ)+1))*Real.sqrt (testPower ν 1 e f) := by
  let D := oscillatorySource (n:=n) (M:=M) ν 1 e b 0-oscillatorySource ν 1 e a 0
  obtain ⟨m,v⟩ := response_source_gap (M:=M) p he hn ha hab
  have r := momentumReverse_gibbs (n:=n) (M:=M) ν 1 e
  have j := hf.comp_measurePreserving r
  have eq : sourceRead ν 1 e b 0 f-sourceRead ν 1 e a 0 f=
      (∫ x,D x*f (momentumReverse x) ∂G)/(V:ℂ) := by
    unfold sourceRead D
    rw [←sub_div]
    simp only [Pi.sub_apply,sub_mul]
    congr 1
    exact (integral_sub
      ((oscillatory_source_power p zero_le_one he hn 0 (ha.trans hab)).1.integrable_mul j)
      ((oscillatory_source_power p zero_le_one he hn 0 ha).1.integrable_mul j)).symm
  have w : (∫ x,‖(f ∘ momentumReverse) x‖^2 ∂G)=∫ x,‖f x‖^2 ∂G :=
    r.hasLaw.integral_comp (hf.aestronglyMeasurable.norm.pow 2)
  have c := integral_mul_norm_le_Lp_mul_Lq (μ:=G) Real.HolderConjugate.two_two
    (f:=D) (g:=f ∘ momentumReverse) (by simpa using m) (by simpa using j)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,w] at c
  have vp := slab_volume_pos (n:=n) (M:=M)
  have ap : 0<area M := by have := NeZero.pos M; unfold area; positivity
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos vp]
  apply (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (by simpa only [norm_mul,Function.comp_apply] using c)) vp.le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt v) (Real.sqrt_nonneg _)) vp.le).trans_eq
  have fp : 0≤∫ x,‖f x‖^2 ∂G := integral_nonneg fun _ => sq_nonneg _
  have t := sub_nonneg.mpr hab
  rw [testPower,←Real.sqrt_mul (by positivity),←Real.sqrt_mul (by positivity),
    show Real.sqrt (area M*(b-a)*(∫ x,‖f x‖^2 ∂G))/V=
      Real.sqrt (area M*(b-a)*(∫ x,‖f x‖^2 ∂G)/V^2) by
        rw [Real.sqrt_div (by positivity),Real.sqrt_sq vp.le] ]
  congr 1
  unfold slabVolume
  field_simp

include hn in
theorem response_matrix_gap {a b : ℝ} (ha : 0≤a) (hab : a≤b) (A : Quad) :
    ‖sourceRead ν 1 e b 0 (fourthWick W A)-sourceRead ν 1 e a 0 (fourthWick W A)‖≤
      shortSourceCost ν ((b-a)/((n:ℝ)+1))*hsDistance A 0 := by
  unfold fourthWick
  rw [return_change_center p he s hn (ha.trans hab),return_change_center p he s hn ha]
  refine ((response_read_gap p he hn ha hab
    (temperate_complex_mem p zero_le_one he (energy_tensor_growth _ _ _))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (return_quadratic_power p he s _))
      (Real.sqrt_nonneg _))).trans_eq ?_
  have g : 0≤returnGramCost ν := (Real.exp_pos _).le
  rw [←mul_assoc (returnGramCost ν),Real.sqrt_mul (by positivity : 0≤returnGramCost ν*2),
    Real.sqrt_sq (layer_size_nonneg _),short_half_size,hs_distance_formula]
  simp only [Pi.zero_apply,sub_zero]
  change _=shortSourceCost ν _*((Real.sqrt V)⁻¹*rowHS A)
  unfold shortSourceCost
  ring

end
end SlabHeat3D
