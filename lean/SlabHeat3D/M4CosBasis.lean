import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# M4: the normalized free-end cosines

growing.tex, le:gr-layer, proof of the third bound: "Decompose `C_j^0` into
free-end cosines …; each normalized cosine is at most `√(2/(n+1))` on the given
layer". With `N=n+1`, `θ_h=πh/N` and `φ_h(l)=a_h\cos((l+½)θ_h)` (`a_0=N^{-1/2}`,
`a_h=(2/N)^{1/2}`), the `φ_h` are orthonormal (`cosB_orth`) and `φ_h(l)²≤2/N`.
-/

namespace SlabHeat3D.CosBasis
open Real Finset
noncomputable section

/-- `2\sin(x/2)∑_{l<N}\cos((l+½)x)=\sin(Nx)`. -/
theorem cos_sum_tele (x : ℝ) (N : ℕ) :
    2*sin (x/2)*∑ l ∈ range N,cos (((l:ℝ)+1/2)*x)=sin (N*x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    have e1 : ((N:ℝ)+1)*x=N*x+x/2+x/2 := by ring
    have e2 : ((N:ℝ)+1/2)*x=N*x+x/2 := by ring
    rw [e1,e2,sin_add (N*x+x/2),sin_add (N*x),cos_add (N*x)]
    have := sin_sq_add_cos_sq (x/2)
    linear_combination (-sin (↑N * x)) * this

theorem cos_sum_zero {N : ℕ} {m : ℤ} (hm : m ≠ 0) (hm2 : |m|<2*N) :
    ∑ l ∈ range N,cos (((l:ℝ)+1/2)*(π*m/N))=0 := by
  have hN : (0:ℝ)<N := by
    have : (0:ℤ)<2*N := lt_of_le_of_lt (abs_nonneg m) hm2
    exact_mod_cast (show 0<N by omega)
  have h := cos_sum_tele (π*m/N) N
  have hs : sin (N*(π*m/N))=0 := by
    rw [show (N:ℝ)*(π*m/N)=m*π by field_simp]; exact sin_int_mul_pi m
  rw [hs] at h
  have hne : sin (π*m/N/2) ≠ 0 := by
    intro h0
    obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h0
    have : (k:ℝ)*(2*N)=m := by
      have := hk; field_simp at this; nlinarith [pi_pos]
    have hk' : k*(2*N)=m := by exact_mod_cast this
    have : k ≠ 0 := by rintro rfl; simp at hk'; exact hm hk'.symm
    have : 2*(N:ℤ) ≤ |m| := by
      rw [← hk',abs_mul]
      have : 1 ≤ |k| := Int.one_le_abs this
      have : |(2*(N:ℤ))|=2*N := abs_of_nonneg (by positivity)
      nlinarith
    omega
  have := mul_eq_zero.mp h
  rcases this with h1|h1
  · exact absurd (by linarith : sin (π*m/N/2)=0) hne
  · exact h1

/-- The angles `θ_h=πh/N`. -/
def ang (N : ℕ) (h : ℕ) : ℝ := π*h/N

/-- The normalizations. -/
def nrm (N : ℕ) (h : ℕ) : ℝ := if h=0 then Real.sqrt (1/N) else Real.sqrt (2/N)

/-- The normalized cosine `φ_h(l)`. -/
def cosB (N : ℕ) (h l : ℕ) : ℝ := nrm N h*cos (((l:ℝ)+1/2)*ang N h)

theorem cos_prod_sum {N : ℕ} {h h' : ℕ} (hh : h<N) (hh' : h'<N) :
    ∑ l ∈ range N,cos (((l:ℝ)+1/2)*ang N h)*cos (((l:ℝ)+1/2)*ang N h')=
      if h=h' then (if h=0 then (N:ℝ) else N/2) else 0 := by
  have prod : ∀ l : ℕ,cos (((l:ℝ)+1/2)*ang N h)*cos (((l:ℝ)+1/2)*ang N h')=
      (cos (((l:ℝ)+1/2)*(π*((((h:ℤ)-h':ℤ)):ℝ)/N))+cos (((l:ℝ)+1/2)*(π*((((h:ℤ)+h':ℤ)):ℝ)/N)))/2 := by
    intro l
    have e1 : ((l:ℝ)+1/2)*(π*(((h:ℤ)-h':ℤ):ℝ)/N)=((l:ℝ)+1/2)*ang N h-((l:ℝ)+1/2)*ang N h' := by
      simp only [ang]; push_cast; ring
    have e2 : ((l:ℝ)+1/2)*(π*(((h:ℤ)+h':ℤ):ℝ)/N)=((l:ℝ)+1/2)*ang N h+((l:ℝ)+1/2)*ang N h' := by
      simp only [ang]; push_cast; ring
    rw [e1,e2,cos_sub,cos_add]; ring
  simp only [prod]
  rw [← Finset.sum_div,sum_add_distrib]
  have hN : 0<N := by omega
  by_cases e : h=h'
  · subst e
    rw [if_pos rfl]
    simp only [sub_self,Int.cast_zero,mul_zero,zero_div,cos_zero,sum_const,card_range,nsmul_eq_mul,mul_one]
    by_cases h0 : h=0
    · subst h0; simp
    · rw [if_neg h0,cos_sum_zero (m:=(h:ℤ)+h) (by omega) (by rw [abs_of_nonneg (by omega)]; omega)]
      ring
  · rw [if_neg e,cos_sum_zero (m:=(h:ℤ)-h') (by omega) (by rw [abs_lt]; constructor <;> omega)]
    rw [cos_sum_zero (m:=(h:ℤ)+h') (by omega) (by rw [abs_of_nonneg (by omega)]; omega)]
    simp

theorem nrm_sq {N : ℕ} (hN : 0<N) (h : ℕ) : nrm N h^2=if h=0 then 1/(N:ℝ) else 2/N := by
  unfold nrm; split_ifs <;> rw [Real.sq_sqrt (by positivity)]

/-- **Orthonormality of the free-end cosines.** -/
theorem cosB_orth {N : ℕ} {h h' : ℕ} (hh : h<N) (hh' : h'<N) :
    ∑ l ∈ range N,cosB N h l*cosB N h' l=if h=h' then 1 else 0 := by
  have hN : 0<N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have e : ∑ l ∈ range N,cosB N h l*cosB N h' l=nrm N h*nrm N h'*
      ∑ l ∈ range N,cos (((l:ℝ)+1/2)*ang N h)*cos (((l:ℝ)+1/2)*ang N h') := by
    rw [mul_sum]; exact sum_congr rfl fun l _ => by unfold cosB; ring
  rw [e,cos_prod_sum hh hh']
  by_cases e1 : h=h'
  · subst e1
    rw [if_pos rfl,if_pos rfl,← sq,nrm_sq hN]
    split_ifs <;> field_simp
  · rw [if_neg e1,if_neg e1,mul_zero]

theorem cosB_sq_le {N : ℕ} (hN : 0<N) (h l : ℕ) : cosB N h l^2 ≤ 2/N := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  unfold cosB
  rw [mul_pow,nrm_sq hN]
  have hc : cos (((l:ℝ)+1/2)*ang N h)^2 ≤ 1 := cos_sq_le_one _
  have h1 : (1:ℝ)/N ≤ 2/N := by gcongr; norm_num
  split_ifs
  · nlinarith [sq_nonneg (cos (((l:ℝ)+1/2)*ang N h)),div_pos one_pos hNr]
  · nlinarith [sq_nonneg (cos (((l:ℝ)+1/2)*ang N h)),div_pos two_pos hNr]

end

end SlabHeat3D.CosBasis
