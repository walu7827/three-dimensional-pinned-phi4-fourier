import SlabHeat3D.Poly211Data
import SlabHeat3D.Poly211Algebra
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "Mat" => Matrix Bool Bool ℂ
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)

def form211 (a b : ℝ) (J₀ : Mat) := (a:ℂ) • (1:Mat) + (b:ℂ) • J₀

include p in
/-- In energy coordinates the two conjugate polarizations give
Re d₊ times the identity plus (Im d₊ / Ω) times the transposed spin. -/
theorem diagonal_form211 (k : SlabWave) :
    diagonal206 ν k=form211 (real211 ν k) (imag211 ν k) (spin206 ν k) := by
  have t (s : Bool) : d206 ν k s=(real211 ν k:ℂ)+(imag211 ν k:ℂ)*rate206 ν k s := by
    have h := Complex.re_add_im (d206 ν k true)
    have nz : (ω k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne'
    cases s
    · rw [conjugate211 p]
      have u := congrArg (starRingEnd ℂ) h
      rw [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal] at u
      rw [←u]
      simp only [real211,imag211,rate206,waveSign,Bool.false_eq_true,if_false,
        Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one]
      field_simp
    · nth_rw 1 [←h]
      simp only [real211,imag211,rate206,waveSign,if_true,Complex.ofReal_div,Complex.ofReal_one]
      field_simp
  have a (s : Bool) : form211 (real211 ν k) (imag211 ν k) (spin206 ν k)*proj206 s=
      d206 ν k s • proj206 s := by
    rw [form211,add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,spin_left206,smul_smul,
      ←add_smul,t]
  have e : diagonal206 ν k=d206 ν k true • proj206 true+d206 ν k false • proj206 false := by
    ext i j
    simp only [diagonal206,polarSymbol,proj206,of_apply,Fintype.sum_bool,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,mul_assoc]
  rw [e,←a,←a,←mul_add,complete206,mul_one]

def polySymbol211 (ν : ℝ) (P Q : RealPoly211) (k : SlabWave) :=
  form211 (P.value (variables211 ν k)) (Q.value (variables211 ν k)) (spin206 ν k)

include p in
theorem symbol_approx211 {δ : ℝ} (h : 0<δ) :
    ∃ P Q : RealPoly211,∀ k i j,
      ‖(diagonal206 ν k-polySymbol211 ν P Q k) i j‖≤δ := by
  obtain ⟨c,a,b⟩ := data_cont211 p
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,v⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuousOn
  let r := δ/(1+|C|)
  have d : 0<r := div_pos h (by positivity)
  obtain ⟨P,u⟩ := approximate211 c a (fun x y e => (data_fiber211 p x y e).1) d
  obtain ⟨Q,t⟩ := approximate211 c b (fun x y e => (data_fiber211 p x y e).2) d
  refine ⟨P,Q,fun k i j => ?_⟩
  have s : ‖spin206 ν k i j‖≤|C| := by
    have g := (v k trivial).trans (le_abs_self C)
    simp only [spin206,of_apply]
    split_ifs <;> simp only [norm_zero,norm_neg,Complex.norm_real] <;> first | exact g | positivity
  have l : ‖(1:Mat) i j‖≤1 := by simp only [Matrix.one_apply]; split <;> simp
  rw [diagonal_form211 p,polySymbol211,form211,form211,add_sub_add_comm,
    ←sub_smul,←sub_smul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
    smul_eq_mul,←Complex.ofReal_sub,←Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_sub_rev (real211 ν k),
    norm_sub_rev (imag211 ν k)]
  refine (add_le_add (mul_le_mul (u k).le l (norm_nonneg _) d.le)
    (mul_le_mul (t k).le s (norm_nonneg _) d.le)).trans ?_
  rw [←mul_add,div_mul_cancel₀ _ (by positivity : 1+|C|≠0)]

end
end SlabHeat3D.EulerSum
