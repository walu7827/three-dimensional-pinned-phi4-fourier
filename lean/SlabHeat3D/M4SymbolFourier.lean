import SlabHeat3D.M4Symbol

/-!
# M4: the trigonometric polynomials of a symbol are finite sums of plane waves

directional.tex, "Realization of a directional weight": the realization of a symbol uses its
wave-number factors as finite sums of plane waves `e^{ih·k}`, `h∈ℤ³`, whose coefficients give the
(midpoint) kernels. Every element of `trigAlg` is such a sum.
-/

namespace SlabHeat3D.EulerSum
open Finset
noncomputable section

/-- The plane wave `e^{ih·k}`. -/
def pw (h : ℤ × ℤ × ℤ) (k : SlabWave) : ℂ := fourier h.1 k.1*fourier h.2.1 k.2.1*fourier h.2.2 k.2.2

theorem pw_add (h h' : ℤ × ℤ × ℤ) (k : SlabWave) : pw (h+h') k=pw h k*pw h' k := by
  simp only [pw,Prod.fst_add,Prod.snd_add,fourier_add]; push_cast; ring

theorem pw_zero (k : SlabWave) : pw 0 k=1 := by simp [pw,fourier_zero]

/-- A finite plane-wave expansion. -/
def PWSum (T : SlabWave → ℝ) : Prop :=
  ∃ (ι : Type) (F : Finset ι) (c : ι → ℂ) (h : ι → ℤ × ℤ × ℤ),∀ k,(T k:ℂ)=∑ i ∈ F,c i*pw (h i) k

theorem pwsum_const (r : ℝ) : PWSum fun _ => r :=
  ⟨Unit,{()},fun _ => r,fun _ => 0,fun k => by simp [pw_zero]⟩

theorem pwsum_add {T T' : SlabWave → ℝ} (hT : PWSum T) (hT' : PWSum T') : PWSum fun k => T k+T' k := by
  obtain ⟨ι,F,c,h,e⟩ := hT; obtain ⟨ι',F',c',h',e'⟩ := hT'
  refine ⟨ι ⊕ ι',F.disjSum F',Sum.elim c c',Sum.elim h h',fun k => ?_⟩
  rw [Finset.sum_disjSum]; push_cast; rw [e,e']; simp

theorem pwsum_mul {T T' : SlabWave → ℝ} (hT : PWSum T) (hT' : PWSum T') : PWSum fun k => T k*T' k := by
  obtain ⟨ι,F,c,h,e⟩ := hT; obtain ⟨ι',F',c',h',e'⟩ := hT'
  refine ⟨ι × ι',F ×ˢ F',fun i => c i.1*c' i.2,fun i => h i.1+h' i.2,fun k => ?_⟩
  push_cast; rw [e,e',Finset.sum_mul_sum,← Finset.sum_product']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pw_add]; ring

theorem pwsum_cw1 : PWSum fun k : SlabWave => cw k.1 := by
  refine ⟨Bool,univ,fun _ => 1/2,fun b => if b then (1,0,0) else (-1,0,0),fun k => ?_⟩
  simp only [cw,pw,Fintype.univ_bool,mem_singleton,Finset.sum_insert,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton,if_true,Bool.false_eq_true,if_false,fourier_zero,mul_one,fourier_neg]
  rw [Complex.re_eq_add_conj]; ring

theorem pwsum_sw1 : PWSum fun k : SlabWave => sw k.1 := by
  refine ⟨Bool,univ,fun b => if b then -Complex.I/2 else Complex.I/2,fun b => if b then (1,0,0) else (-1,0,0),
    fun k => ?_⟩
  simp only [sw,pw,Fintype.univ_bool,mem_singleton,Finset.sum_insert,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton,if_true,Bool.false_eq_true,if_false,fourier_zero,mul_one,fourier_neg]
  rw [Complex.im_eq_sub_conj]; field_simp; ring_nf; rw [Complex.I_sq]; ring

theorem pwsum_cw2 : PWSum fun k : SlabWave => cw k.2.1 := by
  refine ⟨Bool,univ,fun _ => 1/2,fun b => if b then (0,1,0) else (0,-1,0),fun k => ?_⟩
  simp only [cw,pw,Fintype.univ_bool,mem_singleton,Finset.sum_insert,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton,if_true,Bool.false_eq_true,if_false,fourier_zero,mul_one,one_mul,fourier_neg]
  rw [Complex.re_eq_add_conj]; ring

theorem pwsum_sw2 : PWSum fun k : SlabWave => sw k.2.1 := by
  refine ⟨Bool,univ,fun b => if b then -Complex.I/2 else Complex.I/2,fun b => if b then (0,1,0) else (0,-1,0),
    fun k => ?_⟩
  simp only [sw,pw,Fintype.univ_bool,mem_singleton,Finset.sum_insert,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton,if_true,Bool.false_eq_true,if_false,fourier_zero,mul_one,one_mul,fourier_neg]
  rw [Complex.im_eq_sub_conj]; field_simp; ring_nf; rw [Complex.I_sq]; ring

theorem pwsum_cw3 : PWSum fun k : SlabWave => cw k.2.2 := by
  refine ⟨Bool,univ,fun _ => 1/2,fun b => if b then (0,0,1) else (0,0,-1),fun k => ?_⟩
  simp only [cw,pw,Fintype.univ_bool,mem_singleton,Finset.sum_insert,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton,if_true,Bool.false_eq_true,if_false,fourier_zero,mul_one,one_mul,fourier_neg]
  rw [Complex.re_eq_add_conj]; ring

theorem pwsum_sw3 : PWSum fun k : SlabWave => sw k.2.2 := by
  refine ⟨Bool,univ,fun b => if b then -Complex.I/2 else Complex.I/2,fun b => if b then (0,0,1) else (0,0,-1),
    fun k => ?_⟩
  simp only [sw,pw,Fintype.univ_bool,mem_singleton,Finset.sum_insert,Bool.true_eq_false,not_false_eq_true,
    Finset.sum_singleton,if_true,Bool.false_eq_true,if_false,fourier_zero,mul_one,one_mul,fourier_neg]
  rw [Complex.im_eq_sub_conj]; field_simp; ring_nf; rw [Complex.I_sq]; ring

/-- **Every real trigonometric polynomial is a finite sum of plane waves.** -/
theorem trigAlg_pwsum {T : C(SlabWave,ℝ)} (hT : T ∈ trigAlg) : PWSum T := by
  induction hT using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [trigGen,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pwsum_cw1
    · exact pwsum_sw1
    · exact pwsum_cw2
    · exact pwsum_sw2
    · exact pwsum_cw3
    · exact pwsum_sw3
  | algebraMap r => exact pwsum_const r
  | add x y _ _ hx hy => exact pwsum_add hx hy
  | mul x y _ _ hx hy => exact pwsum_mul hx hy

end
end SlabHeat3D.EulerSum
