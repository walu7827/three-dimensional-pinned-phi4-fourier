import SlabHeat3D.M4RetComm

/-!
# M4: uniform trigonometric approximation of the factors used in (P2)

directional.tex, (P1): "approximate each wave-number factor uniformly". The same approximation, with
complex coefficients and depending on the polarization `s`, is used for the truncated friction symbol
`d^T_s(k)` in the proof of le:dir-return. That symbol is continuous in `k` for fixed `T` (`dT_cont`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum MeasureTheory
noncomputable section

/-- **Uniform trigonometric approximation of a continuous complex symbol** (Stone–Weierstrass on
real and imaginary parts). -/
theorem trig_approx (ρ : Bool → SlabWave → ℂ) (hρ : ∀ s,Continuous (ρ s)) {ε : ℝ} (hε : 0<ε) :
    ∃ (H : Finset (ℤ × ℤ × ℤ)) (c : {e // e ∈ H} → Bool → ℂ),∀ s k,
      ‖∑ e : {e // e ∈ H},c e s*pw e.1 k-ρ s k‖<ε := by
  classical
  have ap : ∀ (s b : Bool),∃ T : trigAlg,∀ k,‖(T : SlabWave → ℝ) k-(if b then (ρ s k).im else (ρ s k).re)‖<ε/2 := by
    intro s b
    have hc : Continuous fun k => if b then (ρ s k).im else (ρ s k).re := by
      cases b
      · simpa using Complex.continuous_re.comp (hρ s)
      · simpa using Complex.continuous_im.comp (hρ s)
    exact ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints trigAlg trigAlg_sep _ hc (ε/2)
      (by positivity)
  choose T hT using ap
  have hTp : ∀ s b,PWSum (T s b : SlabWave → ℝ) := fun s b => trigAlg_pwsum (T s b).2
  choose Hs a ha using fun s b => pwsum_exp (hTp s b)
  set H : Finset (ℤ × ℤ × ℤ) := univ.biUnion fun p : Bool × Bool => Hs p.1 p.2
  have hsub : ∀ s b,Hs s b ⊆ H := fun s b e he => mem_biUnion.mpr ⟨(s,b),mem_univ _,he⟩
  refine ⟨H,fun e s => (if e.1 ∈ Hs s false then a s false e.1 else 0)+
    Complex.I*(if e.1 ∈ Hs s true then a s true e.1 else 0),fun s k => ?_⟩
  have part : ∀ b,∑ e : {e // e ∈ H},(if e.1 ∈ Hs s b then a s b e.1 else 0)*pw e.1 k=((T s b : SlabWave → ℝ) k:ℂ) := by
    intro b
    rw [ha s b k,sum_coe_sort H (fun e => (if e ∈ Hs s b then a s b e else 0)*pw e k)]
    simp only [ite_mul,zero_mul]
    rw [sum_ite_mem,inter_eq_right.mpr (hsub s b)]
  have e : ∑ e : {e // e ∈ H},((if e.1 ∈ Hs s false then a s false e.1 else 0)+
      Complex.I*(if e.1 ∈ Hs s true then a s true e.1 else 0))*pw e.1 k=
      ((T s false : SlabWave → ℝ) k:ℂ)+Complex.I*((T s true : SlabWave → ℝ) k:ℂ) := by
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,part]
  rw [e]
  have e2 : ((T s false : SlabWave → ℝ) k:ℂ)+Complex.I*((T s true : SlabWave → ℝ) k:ℂ)-ρ s k=
      (((T s false : SlabWave → ℝ) k-(ρ s k).re:ℝ):ℂ)+Complex.I*(((T s true : SlabWave → ℝ) k-(ρ s k).im:ℝ):ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im]; ring
    · simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_re,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_im]; ring
  rw [e2]
  have h1 := hT s false k; have h2 := hT s true k
  simp only [Bool.false_eq_true,if_false,if_true] at h1 h2
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  linarith

/-- **The truncated friction symbol is continuous in `k`.** -/
theorem dT_cont {ν : ℝ} (hν : 0<ν) (T : ℝ) (s : Bool) : Continuous fun k => dT ν T k s := by
  have w : Continuous fun k : SlabWave => om ν k :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  have h0 : Continuous fun k : SlabWave => h205 ν 0 k := by
    have h := (h_cont205 hν).comp (continuous_const.prodMk continuous_id : Continuous fun k : SlabWave => ((0:ℝ),k))
    exact h
  unfold dT
  refine Continuous.sub ?_ ?_
  · refine (continuous_const.mul h0).div (Complex.continuous_ofReal.comp w) fun k => ?_
    exact Complex.ofReal_ne_zero.mpr (bare_frequency_pos hν _).ne'
  · refine continuous_const.mul ?_
    have hf : Continuous fun p : SlabWave × ℝ => h205 ν p.2 p.1*Complex.exp (lineRate (om ν p.1) s*p.2) := by
      have hh : Continuous fun p : SlabWave × ℝ => h205 ν p.2 p.1 := by
        have h := (h_cont205 hν).comp (continuous_swap : Continuous fun p : SlabWave × ℝ => (p.2,p.1))
        exact h
      refine hh.mul ?_
      unfold lineRate
      exact Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        (w.comp continuous_fst))).mul (Complex.continuous_ofReal.comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun k t => h205 ν t k*Complex.exp (lineRate (om ν k) s*t)) hf 0 T

end
end SlabHeat3D
