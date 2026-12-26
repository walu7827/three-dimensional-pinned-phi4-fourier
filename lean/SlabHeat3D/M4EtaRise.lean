import SlabHeat3D.M4WinErrNegl
import SlabHeat3D.M4NeglSup
import SlabHeat3D.M4RiseSharp

/-!
# M4: the descent and weight-change terms of the interval step are negligible

Two of the terms bounded by `η_0` in `interval_energy` (`hη1`):
the descent error `2w_i(\sum_{l\le P}E_{il})‖w_iZ_i‖` and the change of the weight on the rise,
`j'‖S_n-S_s‖σ^{j'-1}‖w_{i+1}Z_{i+1}‖\,‖(w_{i+1}/w_i)nε\mathsf R(w_iZ_i)‖`, `j'=2(i+1)+4`.
A sum over `l\le P` of errors negligible along every choice of `l` is negligible when `P+1` is coarse
(`negl_sum_range`, via the maximum `negl_sup`). The weights `w_i=\sqrt{(2i+4)!}` are coarse for
`i\le m_*` (`coarse_facW`). The second term is at most `j'δσ^{j'-1}F_1(W|nε|R_cF_0)` (`rise_sw_le`), and with
`δ\le κ/n`, `nε^2\le ℓ_1` this is `n^{-1/2}\cdot`coarse (`negl_rise_sw`).
-/

namespace SlabHeat3D
open Filter Finset

variable {nS : ℕ → ℕ}

/-- **A coarse number of negligible errors sums to a negligible error.** -/
theorem negl_sum_range (hn : Tendsto nS atTop atTop) (PS : ℕ → ℕ) (hP : Coarse nS (fun k => (PS k:ℝ)+1))
    (f : ℕ → ℕ → ℝ) (h : ∀ lS : ℕ → ℕ,(∀ k,lS k ≤ PS k) → Negl nS (fun k => f k (lS k))) :
    Negl nS (fun k => ∑ l ∈ range (PS k+1),f k l) := by
  have hne : ∀ k,(range (PS k+1)).Nonempty := fun k => ⟨0,by simp⟩
  have hs : Negl nS (fun k => (range (PS k+1)).sup' (hne k) (fun l => |f k l|)) := by
    refine negl_sup (fun k => range (PS k+1)) hne (fun k l => |f k l|) fun σ hσ => ?_
    exact (h σ fun k => Nat.lt_succ_iff.1 (mem_range.1 (hσ k))).mono
      (Eventually.of_forall fun k => by rw [abs_abs])
  refine (hs.mul_coarse hn hP).mono (Eventually.of_forall fun k => ?_)
  have hm : ∀ l ∈ range (PS k+1),|f k l| ≤ (range (PS k+1)).sup' (hne k) (fun l => |f k l|) :=
    fun l hl => le_sup' (fun l => |f k l|) hl
  have h0 : 0 ≤ (range (PS k+1)).sup' (hne k) (fun l => |f k l|) := (abs_nonneg _).trans (hm 0 (by simp))
  calc |∑ l ∈ range (PS k+1),f k l| ≤ ∑ l ∈ range (PS k+1),|f k l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range (PS k+1),(range (PS k+1)).sup' (hne k) (fun l => |f k l|) := sum_le_sum hm
    _ = (range (PS k+1)).sup' (hne k) (fun l => |f k l|)*((PS k:ℝ)+1) := by
        rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg h0,abs_of_nonneg (by positivity)]

/-- The weights `w_i=\sqrt{(2i+4)!}` are coarse for `i\le m_*`. -/
theorem coarse_facW (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) (hi : ∀ᶠ k in atTop,iS k ≤ mStar (nS k)+1) :
    Coarse nS (fun k => facW (iS k)) := by
  refine (Coarse.sqrt' hn (coarse_mStar_fact nS hn 4)).mono ?_
  filter_upwards [hi] with k hk
  unfold facW
  rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  exact_mod_cast Nat.factorial_le (by omega)

/-- The pointwise bound of the weight change on the rise. -/
theorem rise_sw_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] (L : E →L[ℝ] F) {RC : ℝ} (hL : ∀ x,‖L x‖ ≤ RC*‖x‖)
    (d : ℕ) (Δ : G) (Y1 : F) (Y0 : E) (w ne : ℝ) {σ δ F1 F0 : ℝ} (hσ : 0 ≤ σ) (hδ : ‖Δ‖ ≤ δ)
    (h1 : ‖Y1‖ ≤ F1) (h0 : ‖Y0‖ ≤ F0) (hRC : 0 ≤ RC) :
    (d:ℝ)*‖Δ‖*σ^(d-1)*‖Y1‖*‖(w • (ne • L)) Y0‖ ≤ d*δ*σ^(d-1)*F1*(abs w*(abs ne*(RC*F0))) := by
  have e : ‖(w • (ne • L)) Y0‖=abs w*(abs ne*‖L Y0‖) := by
    simp only [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
  rw [e]
  have hY := (hL Y0).trans (mul_le_mul_of_nonneg_left h0 hRC)
  have hσd : 0 ≤ σ^(d-1) := pow_nonneg hσ _
  have hδ0' : 0 ≤ δ := (norm_nonneg Δ).trans hδ
  have a1 : (d:ℝ)*‖Δ‖*σ^(d-1)*‖Y1‖ ≤ d*δ*σ^(d-1)*F1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)) hσd) h1
      (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ0') hσd)
  have a2 : abs w*(abs ne*‖L Y0‖) ≤ abs w*(abs ne*(RC*F0)) := by gcongr
  have hδ0 : 0 ≤ δ := (norm_nonneg Δ).trans hδ
  have hF1 : 0 ≤ F1 := (norm_nonneg Y1).trans h1
  exact mul_le_mul a1 a2 (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ0) hσd) hF1)

/-- **The weight change on the rise is negligible along slab sequences**: `(κ/n)|nε|X` with `X` coarse. -/
theorem negl_rise_sw (hn : Tendsto nS atTop atTop) {κ ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) {εS : ℕ → ℝ}
    (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) {XS : ℕ → ℝ} (hX : Coarse nS XS) :
    Negl nS (fun k => (κ/nS k)*XS k*(abs ((nS k:ℝ)*εS k))) := by
  have hinv : Negl nS (fun k => (nS k:ℝ)^(-(1/2:ℝ))) := negl_rpow (1/2) (by norm_num)
  refine (hinv.mul_coarse hn ((Coarse.const hn (abs κ*Real.sqrt ℓ1)).mul hn hX)).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have h0 : (0:ℝ) < nS k := by linarith
  have hs : Real.sqrt (nS k)*Real.sqrt (nS k)=nS k := Real.mul_self_sqrt h0.le
  have hsp : 0 < Real.sqrt (nS k) := Real.sqrt_pos.2 h0
  have hr : (nS k:ℝ)^(-(1/2:ℝ))=Real.sqrt (nS k)/nS k := by
    rw [Real.rpow_neg h0.le,← Real.sqrt_eq_rpow]; field_simp; rw [Real.sq_sqrt h0.le]
  have hne : abs ((nS k:ℝ)*εS k) ≤ Real.sqrt (nS k)*Real.sqrt ℓ1 := by
    rw [← Real.sqrt_mul h0.le,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by have := hnε k; nlinarith)
  have L : abs ((κ/nS k)*XS k*(abs ((nS k:ℝ)*εS k)))=abs κ/nS k*abs (XS k)*abs ((nS k:ℝ)*εS k) := by
    rw [abs_mul,abs_mul,abs_div,abs_abs,abs_of_pos h0]
  have R : abs ((nS k:ℝ)^(-(1/2:ℝ))*(abs κ*Real.sqrt ℓ1*XS k))=abs κ/nS k*abs (XS k)*(Real.sqrt (nS k)*Real.sqrt ℓ1) := by
    rw [hr,abs_mul,abs_mul,abs_mul,abs_abs,abs_of_nonneg (Real.sqrt_nonneg ℓ1),
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) h0.le)]
    ring
  rw [L,R]
  exact mul_le_mul_of_nonneg_left hne (by positivity)

end SlabHeat3D
