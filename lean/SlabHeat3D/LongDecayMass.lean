import SlabHeat3D.SignedTailLimit
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {T u : ℝ}

theorem density_cauchy {m : Measure ℝ} {f g : ℝ → ℝ}
    (a : MemLp f 2 m) (b : MemLp g 2 m)
    (p : ∀ᵐ t ∂m,0≤f t) (q : ∀ᵐ t ∂m,0≤g t) :
    (∫ t,f t*g t ∂m)≤Real.sqrt (∫ t,f t^2 ∂m)*Real.sqrt (∫ t,g t^2 ∂m) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=m) Real.HolderConjugate.two_two
    (f:=f) (g:=g) p q (by simpa using a) (by simpa using b)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using h

theorem long_decay_square (hu : 0<u) (le : u≤T) :
    (∫ t in Icc u T,markDecay t^2)≤(13/15:ℝ)*u^(-(15:ℝ)/13) := by
  have e : (∫ t in Icc u T,markDecay t^2)=
      ∫ t in Icc u T,(1+t)^(-(28:ℝ)/13) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [markDecay]
    rw [←Real.rpow_mul_natCast (by linarith [ht.1] : 0≤1+t)]
    norm_num
  rw [e,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le le,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-(28:ℝ)/13)) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by
    rw [uIcc_of_le (by linarith : 1+u≤1+T)]
    intro h; linarith only [hu,h.1]⟩)]
  have a : 0≤(1+T)^(-(15:ℝ)/13) := Real.rpow_nonneg (by linarith) _
  have b := Real.rpow_le_rpow_of_nonpos hu (by linarith : u≤1+u)
    (by norm_num : -(15:ℝ)/13≤0)
  norm_num at a b ⊢
  linarith

def densityCut (n : ℕ) := (n:ℝ)^((9:ℝ)/10)

theorem density_cut_pos {n : ℕ} (hn : 0<n) : 0<densityCut n := by
  unfold densityCut; positivity

theorem long_decay_scale {n : ℕ} (hn : 0<n) (le : densityCut n≤T) :
    Real.sqrt (∫ t in Icc (densityCut n) T,markDecay t^2)≤1/Real.sqrt n := by
  have p : (1:ℝ)≤n := by exact_mod_cast hn
  have z : (0:ℝ)<n := by positivity
  rw [one_div,←Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  apply (long_decay_square (density_cut_pos hn) le).trans
  apply (mul_le_of_le_one_left (by unfold densityCut; positivity)
    (show (13/15:ℝ)≤1 by norm_num)).trans
  unfold densityCut
  rw [←Real.rpow_mul z.le,←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le p (by norm_num)

end
end SlabHeat3D
