import SlabHeat3D.M4Params

/-!
# M4: the two conventions of growing.tex as predicates along a sequence of slabs

growing.tex, "Two conventions": "A coarse factor is a quantity at most `exp(Ck^{11}u_*^3)`;
coarse factors are `n^{o(1)}`, and a fixed power of a coarse factor is again one. An error is
negligible if it is at most `n^{-c+o(1)}` for a fixed `c>0` […]. A negligible error multiplied
by a coarse factor stays negligible."

Along a sequence `nS k→∞`: `Coarse nS f` means `|f k|≤(nS k)^c` eventually for every `c>0`,
`Negl nS f` means `|f k|≤(nS k)^{-c}` eventually for some `c>0`. Closure under sums, products,
powers; `exp(Ck^{11}u_*^3)`, `k^p` and `T_*^p=e^{pku_*}` are coarse (`coarse_le`).
-/

namespace SlabHeat3D
open Filter Topology

noncomputable section

variable (nS : ℕ → ℕ)

/-- `f` is at most a coarse factor: `|f|≤n^c` eventually, for every `c>0`. -/
def Coarse (f : ℕ → ℝ) : Prop := ∀ c : ℝ,0<c → ∀ᶠ k in atTop,|f k| ≤ (nS k:ℝ)^c

/-- `f` is negligible: `|f|≤n^{-c}` eventually, for some `c>0`. -/
def Negl (f : ℕ → ℝ) : Prop := ∃ c : ℝ,0<c ∧ ∀ᶠ k in atTop,|f k| ≤ (nS k:ℝ)^(-c)

variable {nS}

theorem npos_eventually (hn : Tendsto nS atTop atTop) : ∀ᶠ k in atTop,(1:ℝ) ≤ nS k := by
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hk
  exact_mod_cast hk

theorem Coarse.mono {f g : ℕ → ℝ} (hg : Coarse nS g) (h : ∀ᶠ k in atTop,|f k| ≤ |g k|) : Coarse nS f :=
  fun c hc => by filter_upwards [hg c hc,h] with k h1 h2; exact h2.trans h1

theorem Negl.mono {f g : ℕ → ℝ} (hg : Negl nS g) (h : ∀ᶠ k in atTop,|f k| ≤ |g k|) : Negl nS f := by
  obtain ⟨c,hc,h1⟩ := hg
  exact ⟨c,hc,by filter_upwards [h1,h] with k h1 h2; exact h2.trans h1⟩

theorem Coarse.const (hn : Tendsto nS atTop atTop) (a : ℝ) : Coarse nS (fun _ => a) := by
  intro c hc
  have h : Tendsto (fun k => (nS k:ℝ)^c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [h.eventually (eventually_ge_atTop |a|)] with k hk; exact hk

theorem Coarse.mul {f g : ℕ → ℝ} (hn : Tendsto nS atTop atTop) (hf : Coarse nS f) (hg : Coarse nS g) :
    Coarse nS (fun k => f k*g k) := by
  intro c hc
  filter_upwards [hf (c/2) (by linarith),hg (c/2) (by linarith),npos_eventually hn] with k h1 h2 h3
  rw [abs_mul]
  calc abs (f k)*abs (g k) ≤ (nS k:ℝ)^(c/2)*(nS k:ℝ)^(c/2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (nS k:ℝ)^c := by rw [← Real.rpow_add (by linarith)]; ring_nf

theorem Coarse.add {f g : ℕ → ℝ} (hn : Tendsto nS atTop atTop) (hf : Coarse nS f) (hg : Coarse nS g) :
    Coarse nS (fun k => f k+g k) := by
  have hm : Coarse nS (fun k => max (abs (f k)) (abs (g k))) := fun c hc => by
    filter_upwards [hf c hc,hg c hc] with k h1 h2
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]; exact max_le h1 h2
  have h2 := (Coarse.const hn 2).mul hn hm
  refine h2.mono (Eventually.of_forall fun k => ?_)
  have h0 : (0:ℝ) ≤ 2*max (abs (f k)) (abs (g k)) := by positivity
  rw [abs_of_nonneg h0]
  calc abs (f k+g k) ≤ abs (f k)+abs (g k) := abs_add_le _ _
    _ ≤ 2*max (abs (f k)) (abs (g k)) := by
      linarith [le_max_left (abs (f k)) (abs (g k)),le_max_right (abs (f k)) (abs (g k))]

theorem Coarse.pow {f : ℕ → ℝ} (hn : Tendsto nS atTop atTop) (hf : Coarse nS f) (p : ℕ) :
    Coarse nS (fun k => f k^p) := by
  induction p with
  | zero => simpa using Coarse.const hn 1
  | succ p ih => simpa [pow_succ] using ih.mul hn hf

theorem Negl.mul_coarse {f g : ℕ → ℝ} (hn : Tendsto nS atTop atTop) (hf : Negl nS f) (hg : Coarse nS g) :
    Negl nS (fun k => f k*g k) := by
  obtain ⟨c,hc,h1⟩ := hf
  refine ⟨c/2,by linarith,?_⟩
  filter_upwards [h1,hg (c/2) (by linarith),npos_eventually hn] with k h1 h2 h3
  rw [abs_mul]
  calc abs (f k)*abs (g k) ≤ (nS k:ℝ)^(-c)*(nS k:ℝ)^(c/2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (nS k:ℝ)^(-(c/2)) := by rw [← Real.rpow_add (by linarith)]; ring_nf

theorem Negl.add {f g : ℕ → ℝ} (hn : Tendsto nS atTop atTop) (hf : Negl nS f) (hg : Negl nS g) :
    Negl nS (fun k => f k+g k) := by
  obtain ⟨c,hc,h1⟩ := hf
  obtain ⟨d,hd,h2⟩ := hg
  have hm : 0<min c d := lt_min hc hd
  refine ⟨min c d/2,by linarith,?_⟩
  have hbig : Tendsto (fun k => (nS k:ℝ)^(min c d/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [h1,h2,npos_eventually hn,hbig.eventually (eventually_ge_atTop 2)] with k h1 h2 h3 h4
  have hn0 : (0:ℝ)<nS k := by linarith
  have a1 : (nS k:ℝ)^(-c) ≤ (nS k:ℝ)^(-min c d) :=
    Real.rpow_le_rpow_of_exponent_le h3 (by linarith [min_le_left c d])
  have a2 : (nS k:ℝ)^(-d) ≤ (nS k:ℝ)^(-min c d) :=
    Real.rpow_le_rpow_of_exponent_le h3 (by linarith [min_le_right c d])
  have e : (nS k:ℝ)^(-min c d)=(nS k:ℝ)^(-(min c d/2))*(nS k:ℝ)^(-(min c d/2)) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hi : (nS k:ℝ)^(-(min c d/2)) ≤ 1/2 := by
    rw [Real.rpow_neg hn0.le,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hp : 0 ≤ (nS k:ℝ)^(-(min c d/2)) := by positivity
  calc abs (f k+g k) ≤ abs (f k)+abs (g k) := abs_add_le _ _
    _ ≤ 2*(nS k:ℝ)^(-min c d) := by linarith
    _ ≤ (nS k:ℝ)^(-(min c d/2)) := by rw [e]; nlinarith

theorem negl_rpow (c : ℝ) (hc : 0<c) : Negl nS (fun k => (nS k:ℝ)^(-c)) :=
  ⟨c,hc,Eventually.of_forall fun k => by rw [abs_of_nonneg (by positivity)]⟩

theorem Negl.tendsto {f : ℕ → ℝ} (hn : Tendsto nS atTop atTop) (hf : Negl nS f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨c,hc,h1⟩ := hf
  have h : Tendsto (fun k => (nS k:ℝ)^(-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp (tendsto_natCast_atTop_atTop.comp hn)
  exact squeeze_zero_norm' h1 h

/-- **`exp(Ck^{11}u_*^3)` is coarse.** -/
theorem coarse_exp (hn : Tendsto nS atTop atTop) {C : ℝ} (hC : 0 ≤ C) :
    Coarse nS (fun k => Real.exp (C*((cutDegree (nS k):ℝ)^11*cutU (nS k)^3))) := by
  intro c hc
  filter_upwards [hn.eventually (coarse_le hC hc)] with k hk
  rw [abs_of_pos (Real.exp_pos _)]; exact hk

theorem cutU_nonneg (n : ℕ) : 0 ≤ cutU n := Real.log_nonneg (by have := (Nat.cast_nonneg (α:=ℝ) (cutDegree n)); linarith)

theorem cutU_ge (n : ℕ) : Real.log 2 ≤ cutU n := Real.log_le_log (by norm_num) (by
  have := (Nat.cast_nonneg (α:=ℝ) (cutDegree n)); linarith)

/-- A bound `|f|≤exp(C(1+k^{11}u_*^3))` gives a coarse `f`. -/
theorem coarse_of_le_exp (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ k in atTop,|f k| ≤ Real.exp (C*(1+(cutDegree (nS k):ℝ)^11*cutU (nS k)^3))) : Coarse nS f := by
  have hc := (Coarse.const hn (Real.exp C)).mul hn (coarse_exp hn hC)
  refine hc.mono ?_
  filter_upwards [h] with k hk
  have hpos : 0<Real.exp C*Real.exp (C*((cutDegree (nS k):ℝ)^11*cutU (nS k)^3)) := by positivity
  rw [abs_of_pos hpos,← Real.exp_add]
  refine hk.trans (le_of_eq ?_); congr 1; ring

/-- `k^{11}u_*^3≥k` and `≥u_*^3·(log 2)^0`-type comparisons: `k·u_*≤k^{11}u_*^3` once `k≥1`. -/
theorem ku_le (n : ℕ) : (cutDegree n:ℝ)*cutU n ≤ 4*(1+(cutDegree n:ℝ)^11*cutU n^3) := by
  have hk := (Nat.cast_nonneg (α:=ℝ) (cutDegree n))
  have hu := cutU_nonneg n
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at this ⊢; linarith
  rcases lt_or_ge (cutDegree n:ℝ) 1 with h | h
  · have hk0 : cutDegree n=0 := by exact_mod_cast (show cutDegree n<1 by exact_mod_cast h) |> Nat.lt_one_iff.mp
    simp [hk0]
  · have hu1 : (1:ℝ)/2 ≤ cutU n := hl.trans (cutU_ge n)
    have h11 : (cutDegree n:ℝ) ≤ (cutDegree n:ℝ)^11 := le_self_pow₀ h (by norm_num)
    have h4 : 1 ≤ 4*cutU n^2 := by nlinarith
    have hu3 : cutU n ≤ 4*cutU n^3 := by nlinarith [mul_le_mul_of_nonneg_left h4 hu]
    nlinarith [mul_le_mul h11 hu3 hu (by positivity)]

/-- **`T_*^p=e^{pku_*}` is coarse**, and so is `k^p`. -/
theorem coarse_Tstar (hn : Tendsto nS atTop atTop) {p : ℝ} (hp : 0 ≤ p) :
    Coarse nS (fun k => Real.exp (p*((cutDegree (nS k):ℝ)*cutU (nS k)))) :=
  coarse_of_le_exp hn (C:=4*p) (by positivity) (Eventually.of_forall fun k => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (ku_le _) hp).trans (le_of_eq (by ring))))

theorem coarse_k (hn : Tendsto nS atTop atTop) : Coarse nS (fun k => (cutDegree (nS k):ℝ)) :=
  coarse_of_le_exp hn (C:=8) (by norm_num) (Eventually.of_forall fun k => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hk := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))
    have h1 := ku_le (nS k)
    have hl : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at this ⊢; linarith
    have hu1 : (1:ℝ)/2 ≤ cutU (nS k) := hl.trans (cutU_ge _)
    have := Real.add_one_le_exp (8*(1+(cutDegree (nS k):ℝ)^11*cutU (nS k)^3))
    nlinarith)

end

end SlabHeat3D
