import SlabHeat3D.M4AsympCut
import SlabHeat3D.M4DirPenalty
import SlabHeat3D.M4Params

/-!
# M4: the scales of the growing-degree test

technical.tex, "A growing-degree test": with `k` the cut degree and `u_*=\log(2+k)`,
`B_*=k`, `P_*=⌈k^8u_*^2⌉` (`Pstar`), `s_i=0` through `i=k`, then `s_{k+h}=j_{k+h}e^{2(7/5)^{h-1}}`
(`scTest`, with `penS` of pr:dir-energy), stopping at the first `s_m\ge e^{k^8}` (`hStar`, `mTest`).
"Thus `m=k+O(\log k)`": here `m+4\le m_*` (`mTest_le`), so every level of the test, its rise and
the test grades `j\pm2` stay below `d_*=2(m_*+1)`.
-/

namespace SlabHeat3D
open Filter Topology FiniteMin

noncomputable section

/-- The total number of insertions `P_*=⌈k^8u_*^2⌉`. -/
def Pstar (n : ℕ) : ℕ := ⌈(cutDegree n:ℝ)^8*cutU n^2⌉₊

/-- The degrees `j_{k+h}=4+2(k+h)` of the penalized levels. -/
def penJ (n : ℕ) (h : ℕ) : ℝ := ((2*(cutDegree n+h)+4 : ℕ) : ℝ)

/-- The penalties `s_i`: zero through `i=k`, then `s_{k+h}=j_{k+h}e^{2(7/5)^{h-1}}`. -/
def scTest (n : ℕ) (i : ℕ) : ℝ := if i ≤ cutDegree n then 0 else penS (penJ n) (i-cutDegree n)

/-- A witness for the stopping level: `N=⌈\log(k^8+1)/\log(7/5)⌉`. -/
def penN (n : ℕ) : ℕ := ⌈Real.log ((cutDegree n:ℝ)^8+1)/Real.log (7/5)⌉₊

theorem log75_pos : 0 < Real.log (7/5:ℝ) := Real.log_pos (by norm_num)

theorem pow75_ge (n : ℕ) : (cutDegree n:ℝ)^8+1 ≤ (7/5:ℝ)^(penN n) := by
  have hk : 0 < (cutDegree n:ℝ)^8+1 := by positivity
  have h1 : Real.log ((cutDegree n:ℝ)^8+1)/Real.log (7/5) ≤ penN n := Nat.le_ceil _
  have h2 : Real.log ((cutDegree n:ℝ)^8+1) ≤ penN n*Real.log (7/5) := by
    rwa [div_le_iff₀ log75_pos] at h1
  have e : (7/5:ℝ)^(penN n)=Real.exp (penN n*Real.log (7/5)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [e,← Real.exp_log hk]
  exact Real.exp_le_exp.2 h2

theorem pen_witness (n : ℕ) : Real.exp ((cutDegree n:ℝ)^8) ≤ penS (penJ n) (penN n+1) := by
  unfold penS
  have hj : (1:ℝ) ≤ penJ n (penN n+1) := by unfold penJ; norm_cast; omega
  have e : penN n+1-1=penN n := by omega
  rw [e]
  have h := pow75_ge n
  have : Real.exp ((cutDegree n:ℝ)^8) ≤ Real.exp (2*(7/5:ℝ)^(penN n)) :=
    Real.exp_le_exp.2 (by have := pow_nonneg (show (0:ℝ) ≤ 7/5 by norm_num) (penN n); linarith)
  have := Real.exp_pos (2*(7/5:ℝ)^(penN n))
  nlinarith

theorem pen_exists (n : ℕ) : ∃ h,1 ≤ h ∧ Real.exp ((cutDegree n:ℝ)^8) ≤ penS (penJ n) h :=
  ⟨penN n+1,by omega,pen_witness n⟩

/-- The number of penalized levels: the first `h\ge1` with `s_{k+h}\ge e^{k^8}`. -/
def hStar (n : ℕ) : ℕ := Nat.find (pen_exists n)

/-- The last level `m=k+h_*` of the test. -/
def mTest (n : ℕ) : ℕ := cutDegree n+hStar n

theorem hStar_spec (n : ℕ) : 1 ≤ hStar n ∧ Real.exp ((cutDegree n:ℝ)^8) ≤ penS (penJ n) (hStar n) :=
  Nat.find_spec (pen_exists n)

theorem hStar_le (n : ℕ) : hStar n ≤ penN n+1 := Nat.find_min' (pen_exists n) ⟨by omega,pen_witness n⟩

theorem log75_ge : (1:ℝ)/4 ≤ Real.log (7/5) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h : Real.exp ((1:ℝ)/4)^4=Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h0 := Real.exp_pos ((1:ℝ)/4)
  by_contra hc; push Not at hc
  have : (7/5:ℝ)^4 < Real.exp ((1:ℝ)/4)^4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  rw [h] at this; norm_num at this; linarith

theorem penN_le (n : ℕ) : (penN n:ℝ) ≤ 32*Real.log ((cutDegree n:ℝ)+1)+1 := by
  set k := (cutDegree n:ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hk8 : 0 ≤ k^8 := by positivity
  have hl : 0 ≤ Real.log (k^8+1) := Real.log_nonneg (by linarith)
  have h1 : (penN n:ℝ) < Real.log (k^8+1)/Real.log (7/5)+1 := Nat.ceil_lt_add_one (div_nonneg hl log75_pos.le)
  have hp : k^8+1 ≤ (k+1)^8 := by
    have e : (k+1)^8=k^8+1+(8*k^7+28*k^6+56*k^5+70*k^4+56*k^3+28*k^2+8*k) := by ring
    have : 0 ≤ 8*k^7+28*k^6+56*k^5+70*k^4+56*k^3+28*k^2+8*k := by positivity
    linarith
  have h2 : Real.log (k^8+1) ≤ 8*Real.log (k+1) := by
    have e : 8*Real.log (k+1)=Real.log ((k+1)^8) := by rw [Real.log_pow]; norm_num
    rw [e]; exact Real.log_le_log (by positivity) hp
  have h3 : Real.log (k^8+1)/Real.log (7/5) ≤ 4*Real.log (k^8+1) := by
    rw [div_le_iff₀ log75_pos]; nlinarith [log75_ge]
  linarith

/-- **`m+4\le m_*`**: the test stays inside the degree `d_*`. -/
theorem mTest_le (n : ℕ) : mTest n+4 ≤ mStar n := by
  have hk : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
  set s := Real.sqrt ((cutDegree n:ℝ)+1)
  have hs : s^2=(cutDegree n:ℝ)+1 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlog : Real.log ((cutDegree n:ℝ)+1) ≤ 2*(s-1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < s by positivity)
    have e : Real.log ((cutDegree n:ℝ)+1)=2*Real.log s := by rw [← hs,Real.log_pow]; norm_num
    linarith
  have hN := (penN_le n)
  have hh := hStar_le n
  have hh' : (hStar n:ℝ) ≤ penN n+1 := by exact_mod_cast hh
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log (2+Real.log n) :=
    Real.log_le_log (by norm_num) (by linarith [Real.log_natCast_nonneg n])
  have hc : (10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)) ≤ ⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊ :=
    Nat.le_ceil _
  have key : ((mTest n:ℕ):ℝ)+5 ≤ ⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊ := by
    unfold mTest; push_cast
    nlinarith [sq_nonneg (3*s-32/3)]
  have : mTest n+5 ≤ ⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊ := by exact_mod_cast key
  unfold mStar; omega

theorem pow75_le (n : ℕ) : (7/5:ℝ)^(penN n) ≤ 7/5*((cutDegree n:ℝ)^8+1) := by
  have hk : 0 < (cutDegree n:ℝ)^8+1 := by positivity
  have hk8 : (0:ℝ) ≤ (cutDegree n:ℝ)^8 := by positivity
  have hl : 0 ≤ Real.log ((cutDegree n:ℝ)^8+1) := Real.log_nonneg (by linarith)
  have h1 : (penN n:ℝ) < Real.log ((cutDegree n:ℝ)^8+1)/Real.log (7/5)+1 :=
    Nat.ceil_lt_add_one (div_nonneg hl log75_pos.le)
  have h2 : (penN n:ℝ)*Real.log (7/5) ≤ Real.log ((cutDegree n:ℝ)^8+1)+Real.log (7/5) := by
    have := mul_lt_mul_of_pos_right h1 log75_pos
    rw [add_mul,div_mul_cancel₀ _ log75_pos.ne',one_mul] at this; linarith
  have e : (7/5:ℝ)^(penN n)=Real.exp (penN n*Real.log (7/5)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [e]
  calc Real.exp (penN n*Real.log (7/5)) ≤ Real.exp (Real.log ((cutDegree n:ℝ)^8+1)+Real.log (7/5)) :=
        Real.exp_le_exp.2 h2
    _ = 7/5*((cutDegree n:ℝ)^8+1) := by rw [Real.exp_add,Real.exp_log hk,Real.exp_log (by norm_num)]; ring

/-- **The penalties are at most `(2m+4)e^{3(k^8+1)}`**: `\log s_m\le Ck^8`. -/
theorem scTest_le (n : ℕ) {i : ℕ} (hi : i ≤ mTest n) :
    0 ≤ scTest n i ∧ scTest n i ≤ ((2*mTest n+4:ℕ):ℝ)*Real.exp (3*((cutDegree n:ℝ)^8+1)) := by
  have hE : 0 ≤ Real.exp (3*((cutDegree n:ℝ)^8+1)) := (Real.exp_pos _).le
  unfold scTest
  split_ifs with h
  · exact ⟨le_rfl,by positivity⟩
  · unfold penS penJ
    have hh := hStar_le n
    have hj : ((2*(cutDegree n+(i-cutDegree n))+4:ℕ):ℝ) ≤ ((2*mTest n+4:ℕ):ℝ) := by
      norm_cast; unfold mTest at hi ⊢; omega
    have hp : (7/5:ℝ)^(i-cutDegree n-1) ≤ (7/5:ℝ)^(penN n) :=
      pow_le_pow_right₀ (by norm_num) (by unfold mTest at hi; omega)
    have hq := pow75_le n
    have he : Real.exp (2*(7/5:ℝ)^(i-cutDegree n-1)) ≤ Real.exp (3*((cutDegree n:ℝ)^8+1)) :=
      Real.exp_le_exp.2 (by have : (0:ℝ) ≤ (cutDegree n:ℝ)^8 := by positivity
                            linarith)
    exact ⟨by positivity,mul_le_mul hj he (Real.exp_pos _).le (by positivity)⟩

variable {nS : ℕ → ℕ}

/-- **The penalties are coarse**: the bound of `scTest_le` is `n^{o(1)}`. -/
theorem coarse_scTest (hn : Tendsto nS atTop atTop) :
    Coarse nS (fun j => ((2*mTest (nS j)+4:ℕ):ℝ)*Real.exp (3*((cutDegree (nS j):ℝ)^8+1))) := by
  have h1 : Coarse nS (fun j => (((2*(mStar (nS j)+1)+0).factorial:ℕ):ℝ)) := coarse_mStar_fact nS hn 0
  have h2 := coarse_cut11 (nS:=nS) hn (C:=3) (by norm_num)
  refine (h1.mul hn h2).mono (Eventually.of_forall fun j => ?_)
  have hk : (0:ℝ) ≤ cutDegree (nS j) := Nat.cast_nonneg _
  have hm := mTest_le (nS j)
  have a1 : ((2*mTest (nS j)+4:ℕ):ℝ) ≤ (((2*(mStar (nS j)+1)+0).factorial:ℕ):ℝ) := by
    norm_cast; exact (show 2*mTest (nS j)+4 ≤ 2*(mStar (nS j)+1)+0 by omega).trans (Nat.self_le_factorial _)
  have a2 : Real.exp (3*((cutDegree (nS j):ℝ)^8+1)) ≤ Real.exp (3*((cutDegree (nS j):ℝ)+1)^11) := by
    refine Real.exp_le_exp.2 ?_
    have b1 : (1:ℝ) ≤ (cutDegree (nS j):ℝ)+1 := by linarith
    have b2 : ((cutDegree (nS j):ℝ)+1)^8 ≤ ((cutDegree (nS j):ℝ)+1)^11 := pow_le_pow_right₀ b1 (by norm_num)
    have b3 : (cutDegree (nS j):ℝ)^8+1 ≤ ((cutDegree (nS j):ℝ)+1)^8 := by
      have e : ((cutDegree (nS j):ℝ)+1)^8=(cutDegree (nS j):ℝ)^8+1+(8*(cutDegree (nS j):ℝ)^7+28*(cutDegree (nS j):ℝ)^6+
        56*(cutDegree (nS j):ℝ)^5+70*(cutDegree (nS j):ℝ)^4+56*(cutDegree (nS j):ℝ)^3+28*(cutDegree (nS j):ℝ)^2+
        8*(cutDegree (nS j):ℝ)) := by ring
      rw [e]; have : (0:ℝ) ≤ 8*(cutDegree (nS j):ℝ)^7+28*(cutDegree (nS j):ℝ)^6+
        56*(cutDegree (nS j):ℝ)^5+70*(cutDegree (nS j):ℝ)^4+56*(cutDegree (nS j):ℝ)^3+28*(cutDegree (nS j):ℝ)^2+
        8*(cutDegree (nS j):ℝ) := by positivity
      linarith
    linarith
  rw [abs_of_nonneg (by positivity),abs_mul,abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)

end
end SlabHeat3D
