import SlabHeat3D.M4RetPair3

/-!
# M4, le:dir-return: the flip symmetry of the cut weighted symbol

For real weights with `g_{\bar b}(-k)=g_b(k)` the signed links satisfy
`\overline{w_b(-k)}=w_{\bar b}(k)`, hence `\overline{h^σ_t(-q)}=h^{\bar σ}_t(q)` and
`ρ^T_{\bar s}(q)=\overline{ρ^T_s(-q)}` (`retSym_flip`): the multiplier of `cut3_leg` is the
symbol of a real matrix.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
open scoped ComplexConjugate Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000

local notation "Fn" => PacketPoint → ℂ

theorem step_argneg (a : RelativeStep) (k : SlabWave) : stepWave a (-k)=stepWave (-a) k := by
  simp only [stepWave,Prod.fst_neg,Prod.snd_neg,fourier_neg,fourier_apply,smul_neg,neg_smul]

/-- The coefficient of the reflected conjugate. -/
theorem lc_reflect {B F : Fn} (hF : ∀ k,F (0,k)=conj (B (0,-k))) (h : RelativeStep) :
    localCoefficient F 0 h=conj (localCoefficient B 0 h) := by
  simp only [localCoefficient]
  rw [← integral_conj,← integral_neg_eq_self (μ:=waveLaw)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [hF,map_mul,Complex.conj_conj,neg_neg,step_argneg,conj_step]

/-- **The triple sum of reflected conjugates.** -/
theorem triSum_reflect {B C D B' C' D' : Fn} (hB : ∀ k,B' (0,k)=conj (B (0,-k)))
    (hC : ∀ k,C' (0,k)=conj (C (0,-k))) (hD : ∀ k,D' (0,k)=conj (D (0,-k))) (q : SlabWave) :
    conj (triSum B C D (-q))=triSum B' C' D' q := by
  simp only [triSum]
  rw [Complex.conj_tsum]
  congr 1; funext h
  simp only [map_mul,lc_reflect hB,lc_reflect hC,lc_reflect hD,conj_step,step_argneg,neg_neg]

variable {ν : ℝ}

theorem om_negk (k : SlabWave) : om ν (-k)=om ν k := by
  show bareFrequency ν (reverseWave (0,k))=_
  exact reverse_frequency ν (0,k)

theorem sAmp_reflect (b : Bool) (t : ℝ) (k : SlabWave) : conj (sAmp ν b (t,-k))=sAmp ν (!b) (t,k) := by
  have e : bareFrequency ν (0,-k)=bareFrequency ν (0,k) := om_negk k
  simp only [sAmp,e,map_div₀,map_pow,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_I]
  congr 2
  have : waveSign (!b)=-waveSign b := by cases b <;> simp [waveSign]
  rw [this]; push_cast; ring

/-- The sign flip `σ↦\bar σ`. -/
def flip3 : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) where
  toFun σ := (!σ.1,!σ.2.1,!σ.2.2)
  invFun σ := (!σ.1,!σ.2.1,!σ.2.2)
  left_inv σ := by simp
  right_inv σ := by simp

theorem hWS_flip {g : Fin 3 → Bool → SlabWave → ℝ} (hg : ∀ l s k,g l (!s) (-k)=g l s k)
    (σ : Bool × Bool × Bool) (t : ℝ) (q : SlabWave) :
    conj (hWS ν g σ t (-q))=hWS ν g (flip3 σ) t q := by
  have one : ∀ (l : Fin 3) (b : Bool) (k : SlabWave),
      slink ν (!b) (rcw (g l (!b))) t (0,k)=conj (slink ν b (rcw (g l b)) t (0,-k)) := by
    intro l b k
    simp only [slink,map_mul,rcw,Complex.conj_ofReal,sAmp_reflect]
    have := hg l (!b) k
    rw [Bool.not_not] at this
    rw [this]
  exact triSum_reflect (one 0 σ.1) (one 1 σ.2.1) (one 2 σ.2.2) q

theorem lineRate_conj (w : ℝ) (s : Bool) (t : ℝ) :
    conj (Complex.exp (lineRate w s*t))=Complex.exp (lineRate w (!s)*t) := by
  rw [← Complex.exp_conj]
  congr 1
  have : waveSign (!s)=-waveSign s := by cases s <;> simp [waveSign]
  simp only [lineRate,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,this]
  push_cast; ring

theorem conj_iint (f : ℝ → ℂ) (T : ℝ) : conj (∫ t in (0)..T,f t)=∫ t in (0)..T,conj (f t) := by
  simp only [intervalIntegral,map_sub,← integral_conj]

/-- **The flip symmetry of the cut weighted symbol.** -/
theorem retSym_flip {g : Fin 3 → Bool → SlabWave → ℝ} (hg : ∀ l s k,g l (!s) (-k)=g l s k)
    (T : ℝ) (s : Bool) (q : SlabWave) :
    retSym ν g T (!s) q=conj (retSym ν g T s (-q)) := by
  simp only [retSym,map_mul,map_sum,conj_iint,om_negk,lineRate_conj,hWS_flip hg]
  have c : conj (3/8:ℂ)=3/8 := by
    rw [show (3/8:ℂ)=((3/8:ℝ):ℂ) by push_cast; ring,Complex.conj_ofReal]
  rw [c]
  congr 1
  exact (Equiv.sum_comp flip3 (fun σ => ∫ t in (0)..T,hWS ν g σ t q*Complex.exp (lineRate (om ν q) (!s)*t))).symm

end
end SlabHeat3D.EulerSum

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

set_option maxHeartbeats 2000000 in
/-- **One leg: the cut three-link periodic return against `\frac16ρ^T(-k)`**, the flip symmetry
discharged. -/
theorem cut3_leg_real {ν : ℝ} (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G Lg : ℝ} (w : WtOK ν g G)
    (hLg : 0 ≤ Lg) (hL : ∀ l b x y,|g l b x-g l b y| ≤ Lg*(ch3 x y)^(1/4:ℝ))
    (hg : ∀ l s k,g l (!s) (-k)=g l s k) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    {j : ℕ} (i : Fin j) (Z : Ten J j) :
    |inner ℝ Z (legOp (cut3 (n:=n) (M:=M) ν (fun l b => rcw (g l b)) T) i Z)-
        inner ℝ Z (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν g T s (-k))) i Z)| ≤
      (1/2)*(T*rate3 ν G Lg T N)*‖Z‖^2+2*(T*(G*(1/ν^2))^3/(4*ν))*(‖cSum (perGen ν n M) Z‖*‖Z‖) :=
  cut3_leg p w hLg hL hg hT hn hM (fun s k => by
    rw [retSym_flip hg T s (-(-k)),neg_neg,map_mul]
    congr 1
    rw [show (1/6:ℂ)=((1/6:ℝ):ℂ) by push_cast; ring,Complex.conj_ofReal]) i Z

end
end SlabHeat3D
