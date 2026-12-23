import SlabHeat3D.M4GrShiftPer

/-!
# M4: the bare periodic generator is bounded

`‖J_{[j]}Z‖≤j√(ν²+12)‖Z‖`: `J e_{k,s}=isΩ(k)e_{k,s}` with `Ω(k)²≤ν²+12`. Used to bound the
commutator cost `cutErrT` of le:gr-loc on tensors with the coarse input.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem bareFrequency_le {ν : ℝ} (x : PacketPoint) : bareFrequency ν x ≤ Real.sqrt (ν^2+12) := by
  unfold bareFrequency limitingNormalMass
  apply Real.sqrt_le_sqrt
  have h (a : WaveCircle) : -1 ≤ (fourier 1 a).re := by
    have := (Complex.abs_re_le_norm (fourier 1 a)).trans_eq (Circle.norm_coe _)
    linarith [neg_abs_le (fourier 1 a).re]
  linarith [h x.2.1,h x.2.2.1,h x.2.2.2]

theorem lam_abs_le {ν : ℝ} (β : SlabGrid n M × Bool) : |lam ν β| ≤ Real.sqrt (ν^2+12) := by
  unfold lam
  rw [abs_mul]
  have hs : |waveSign β.2| = 1 := by cases β.2 <;> simp [waveSign]
  rw [hs,one_mul,abs_of_nonneg (show (0:ℝ) ≤ bareFrequency ν (gridPoint 0 β.1) from Real.sqrt_nonneg _)]
  exact bareFrequency_le _

/-- **`‖J_{[j]}Z‖≤j√(ν²+12)‖Z‖`.** -/
theorem perGen_norm {ν : ℝ} (hν : 0<ν) {j : ℕ} (Z : Ten J j) :
    ‖cSum (perGen ν n M) Z‖ ≤ j*Real.sqrt (ν^2+12)*‖Z‖ := by
  have p1 := tparseval pe_orth pe_compl (cSum (perGen ν n M) Z)
  have p2 := tparseval pe_orth pe_compl Z
  simp only [tcoef_cSum (perGen ν n M) (perGen_tr hν) (lam ν) (perGen_eig hν),norm_mul] at p1
  have hD : ∀ α : Fin j → SlabGrid n M × Bool,
      ‖Complex.I‖*‖((∑ m,lam (n:=n) (M:=M) ν (α m):ℝ):ℂ)‖ ≤ j*Real.sqrt (ν^2+12) := by
    intro α
    rw [Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => lam_abs_le (α i)).trans (le_of_eq ?_))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : ‖cSum (perGen ν n M) Z‖^2 ≤ (j*Real.sqrt (ν^2+12)*‖Z‖)^2 := by
    rw [p1,mul_pow,p2,mul_sum]
    refine sum_le_sum fun α _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hD α) 2) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this

end SlabHeat3D
