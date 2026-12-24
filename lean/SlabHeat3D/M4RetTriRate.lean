import SlabHeat3D.M4RetSample3
import SlabHeat3D.M4RetPerW

/-!
# M4, le:dir-return: the sampled three-link convolution against the infinite lattice

The grid triple convolution `T(k)=∑_zχ_k(-z)∏_lg_l(z)` of three sampled lines and the lattice
triple sum `triSum f_0 f_1 f_2` are both trilinear; the polarization identity
`48xyz=∑_εε_0ε_1ε_2(ε_0x+ε_1y+ε_2z)^3` reduces them to the cubes `finiteCube205`,
`haarCube205` of the eight sign combinations (`triG_polar`, `triSum_polar`), whose difference
is `qsample`. Hence `‖T(k)-triSum f(-k)‖≤\frac16·2L'(12/(N+1))^{1/4}·4K'^2` with `K'=3K`,
`L'=3L` (`triG_rate`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology FejerHolder
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
local notation "Fn" => PacketPoint → ℂ

/-- `±1` as a complex number. -/
abbrev wsc (b : Bool) : ℂ := (waveSign b:ℂ)

/-- The sign product `ε_0ε_1ε_2`. -/
def sg3 (ε : Bool × Bool × Bool) : ℂ := wsc ε.1*wsc ε.2.1*wsc ε.2.2

/-- The signed combination `ε_0f_0+ε_1f_1+ε_2f_2`. -/
def comb3 (f : Fin 3 → Fn) (ε : Bool × Bool × Bool) : Fn := fun x => wsc ε.1*f 0 x+wsc ε.2.1*f 1 x+wsc ε.2.2*f 2 x

theorem polar3 (x y z : ℂ) :
    ∑ ε : Bool × Bool × Bool,sg3 ε*(wsc ε.1*x+wsc ε.2.1*y+wsc ε.2.2*z)^3=48*(x*y*z) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sg3,wsc,waveSign]
  push_cast; ring

variable {n M : ℕ} [NeZero M]

theorem line_comb (f : Fin 3 → Fn) (ε : Bool × Bool × Bool) (z : Site n M) :
    bareGridLine 0 (comb3 f ε) z=wsc ε.1*bareGridLine 0 (f 0) z+wsc ε.2.1*bareGridLine 0 (f 1) z+
      wsc ε.2.2*bareGridLine 0 (f 2) z := by
  simp only [bareGridLine,comb3,mul_add,sum_add_distrib,add_div,mul_div_assoc']
  congr 1; congr 1
  all_goals (congr 1; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring)

/-- **Polarization on the grid.** -/
theorem triG_polar {ν : ℝ} (μ : Fin 3 → SlabGrid n M × Bool → ℂ) (f : Fin 3 → Fn)
    (hμ : ∀ l z,gl ν (μ l) z=bareGridLine 0 (f l) z) (k : SlabGrid n M) :
    triG ν μ k=(1/48)*∑ ε : Bool × Bool × Bool,sg3 ε*finiteCube205 (comb3 f ε) k := by
  simp only [triG,finiteCube205,hμ,line_comb,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have := polar3 (bareGridLine 0 (f 0) z) (bareGridLine 0 (f 1) z) (bareGridLine 0 (f 2) z)
  calc slabChar k (-z)*(bareGridLine 0 (f 0) z*bareGridLine 0 (f 1) z*bareGridLine 0 (f 2) z)
      = 1/48*(slabChar k (-z)*∑ ε : Bool × Bool × Bool,sg3 ε*(wsc ε.1*bareGridLine 0 (f 0) z+
          wsc ε.2.1*bareGridLine 0 (f 1) z+wsc ε.2.2*bareGridLine 0 (f 2) z)^3) := by
        rw [this]; ring
    _ = _ := by rw [mul_sum,mul_sum]; exact sum_congr rfl fun ε _ => by ring

variable {K : ℝ}

theorem lc_comb {f : Fin 3 → Fn} (hc : ∀ l,Continuous fun k : SlabWave => f l (0,k)) (ε : Bool × Bool × Bool)
    (h : RelativeStep) :
    localCoefficient (comb3 f ε) 0 h=wsc ε.1*localCoefficient (f 0) 0 h+wsc ε.2.1*localCoefficient (f 1) 0 h+
      wsc ε.2.2*localCoefficient (f 2) 0 h := by
  have ci : ∀ l,Integrable (fun k => f l (0,k)*conj (stepWave h k)) waveLaw := fun l =>
    ((hc l).mul (Complex.continuous_conj.comp (by unfold stepWave; fun_prop))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [localCoefficient,comb3,add_mul,mul_assoc]
  have i01 : Integrable (fun k => wsc ε.1*(f 0 (0,k)*conj (stepWave h k))+wsc ε.2.1*(f 1 (0,k)*conj (stepWave h k)))
      waveLaw := ((ci 0).const_mul _).add ((ci 1).const_mul _)
  rw [integral_add i01 ((ci 2).const_mul _),integral_add ((ci 0).const_mul _) ((ci 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]

theorem comb_cont {f : Fin 3 → Fn} (hc : ∀ l,Continuous fun k : SlabWave => f l (0,k)) (ε : Bool × Bool × Bool) :
    Continuous fun k : SlabWave => comb3 f ε (0,k) := by
  simp only [comb3]
  exact ((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add (continuous_const.mul (hc 2))

theorem wsc_norm (b : Bool) : ‖wsc b‖=1 := by cases b <;> simp [wsc,waveSign]

theorem comb_bound {f : Fin 3 → Fn} (hb : ∀ l k,‖f l (0,k)‖ ≤ K) (ε : Bool × Bool × Bool) (k : SlabWave) :
    ‖comb3 f ε (0,k)‖ ≤ 3*K := by
  simp only [comb3]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (wsc ε.1*f 0 (0,k)) (wsc ε.2.1*f 1 (0,k))
  simp only [norm_mul,wsc_norm,one_mul] at this ⊢
  linarith [hb 0 k,hb 1 k,hb 2 k]

/-- **Polarization on the infinite lattice**: `triSum f_0f_1f_2(q)=\frac1{48}∑_εε_0ε_1ε_2\,
haarCube(∑ε_lf_l)(-q)`. -/
theorem triSum_polar {f : Fin 3 → Fn} (hK : 0 ≤ K) (hc : ∀ l,Continuous fun k : SlabWave => f l (0,k))
    (hb : ∀ l k,‖f l (0,k)‖ ≤ K) (q : SlabWave) :
    triSum (f 0) (f 1) (f 2) q=(1/48)*∑ ε : Bool × Bool × Bool,sg3 ε*haarCube205 (comb3 f ε) (-q) := by
  have hs : ∀ ε : Bool × Bool × Bool,Summable fun h : RelativeStep =>
      sg3 ε*(stepWave h (-q)*localCoefficient (comb3 f ε) 0 h^3) := by
    intro ε
    have s := tri_summable (comb_cont hc ε) (comb_cont hc ε) (by positivity : (0:ℝ) ≤ 3*K) (by positivity)
      (comb_bound hb ε) (comb_bound hb ε) (by positivity : (0:ℝ) ≤ 3*K)
      (coeff_bound205 (comb_cont hc ε) (by positivity) (comb_bound hb ε)) q
    refine (s.mul_left (sg3 ε)).congr fun h => ?_
    have : stepWave (-h) q=stepWave h (-q) := by
      simp only [stepWave,Prod.fst_neg,Prod.snd_neg,fourier_neg,fourier_apply]
      simp only [neg_smul,smul_neg]
    rw [this]; ring
  have hs' : ∀ ε : Bool × Bool × Bool,Summable fun h : RelativeStep =>
      1/48*(sg3 ε*(stepWave h (-q)*localCoefficient (comb3 f ε) 0 h^3)) := fun ε => (hs ε).mul_left _
  simp only [haarCube205,mul_sum]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun ε _ => hs' ε,triSum]
  congr 1; funext h
  have e : stepWave (-h) q=stepWave h (-q) := by
    simp only [stepWave,Prod.fst_neg,Prod.snd_neg,fourier_neg,fourier_apply]
    simp only [neg_smul,smul_neg]
  simp only [lc_comb hc]
  have := polar3 (localCoefficient (f 0) 0 h) (localCoefficient (f 1) 0 h) (localCoefficient (f 2) 0 h)
  rw [e]
  calc stepWave h (-q)*(localCoefficient (f 0) 0 h*localCoefficient (f 1) 0 h*localCoefficient (f 2) 0 h)
      = 1/48*(stepWave h (-q)*∑ ε : Bool × Bool × Bool,sg3 ε*(wsc ε.1*localCoefficient (f 0) 0 h+
          wsc ε.2.1*localCoefficient (f 1) 0 h+wsc ε.2.2*localCoefficient (f 2) 0 h)^3) := by
        rw [this]; ring
    _ = _ := by
        rw [mul_sum,mul_sum]; exact sum_congr rfl fun ε _ => by ring

/-- **The sampled three-link convolution against the lattice, with a rate.** -/
theorem triG_rate {ν : ℝ} (μ : Fin 3 → SlabGrid n M × Bool → ℂ) {f : Fin 3 → Fn}
    (hμ : ∀ l z,gl ν (μ l) z=bareGridLine 0 (f l) z) {L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hc : ∀ l,Continuous fun k : SlabWave => f l (0,k)) (hb : ∀ l k,‖f l (0,k)‖ ≤ K)
    (hH : ∀ l x y,‖f l (0,x)-f l (0,y)‖ ≤ L*(ch3 x y)^(1/4:ℝ)) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (k : SlabGrid n M) :
    ‖triG ν μ k-triSum (f 0) (f 1) (f 2) (-(gridPoint 0 k).2)‖ ≤
      (1/6)*(2*(3*L*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(3*K)^2)) := by
  rw [triG_polar μ f hμ,triSum_polar hK hc hb,neg_neg,← mul_sub,← sum_sub_distrib]
  have hH' : ∀ ε : Bool × Bool × Bool,∀ x y,‖comb3 f ε (0,x)-comb3 f ε (0,y)‖ ≤ 3*L*(ch3 x y)^(1/4:ℝ) := by
    intro ε x y
    have e : comb3 f ε (0,x)-comb3 f ε (0,y)=wsc ε.1*(f 0 (0,x)-f 0 (0,y))+wsc ε.2.1*(f 1 (0,x)-f 1 (0,y))+
        wsc ε.2.2*(f 2 (0,x)-f 2 (0,y)) := by simp only [comb3]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (wsc ε.1*(f 0 (0,x)-f 0 (0,y))) (wsc ε.2.1*(f 1 (0,x)-f 1 (0,y)))
    simp only [norm_mul,wsc_norm,one_mul] at this ⊢
    linarith [hH 0 x y,hH 1 x y,hH 2 x y]
  have one : ∀ ε : Bool × Bool × Bool,‖sg3 ε*finiteCube205 (comb3 f ε) k-sg3 ε*haarCube205 (comb3 f ε) (gridPoint 0 k).2‖ ≤
      2*(3*L*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(3*K)^2) := by
    intro ε
    rw [← mul_sub,norm_mul,show ‖sg3 ε‖=1 by rw [sg3,norm_mul,norm_mul,wsc_norm,wsc_norm,wsc_norm]; norm_num,one_mul]
    exact qsample (by positivity) (by positivity) (comb_cont hc ε) (comb_bound hb ε) (hH' ε) hn hM k
  rw [norm_mul,show ‖(1/48:ℂ)‖=1/48 by norm_num]
  calc 1/48*‖∑ ε : Bool × Bool × Bool,(sg3 ε*finiteCube205 (comb3 f ε) k-sg3 ε*haarCube205 (comb3 f ε) (gridPoint 0 k).2)‖
      ≤ 1/48*∑ _ε : Bool × Bool × Bool,2*(3*L*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(3*K)^2) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun ε _ => one ε)) (by norm_num)
    _ = _ := by simp; ring

end
end SlabHeat3D.EulerSum
