import SlabHeat3D.M4CosBasis

/-!
# M4: counting the normal angles in a frequency window (le:gr-layer)

growing.tex, le:gr-layer: "The remaining normal angles `πh/(n+1)` then lie in an
interval of length `Cn^{-1/8}`, so there are at most `C(1+n^{1-1/16})` of them".

`cos_gap`: on `[0,π]`, `2(a-b)²/π²≤|\cos a-\cos b|`. `card_diam`: a set of naturals of
diameter `≤D` has at most `D+1` elements. `angle_count`: if the frequencies
`ω_h=√(c-2\cos θ_h)` (`c-2≥ν²>0`, `c+2≤W²`) lie in a window of width `2δ`, then
there are at most `N√(δW)+1` of them.
-/

namespace SlabHeat3D.CosBasis
open Real Finset
noncomputable section

theorem sin_ge_of_mem {d m : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ π/2) (hm1 : d ≤ m) (hm2 : m ≤ π-d) :
    sin d ≤ sin m := by
  by_cases h : m ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hm1
  · rw [← sin_pi_sub m]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem cos_gap {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π) (hb : 0 ≤ b) (hb' : b ≤ π) :
    2*(a-b)^2/π^2 ≤ |cos a-cos b| := by
  wlog hab : b ≤ a generalizing a b
  · have := this hb hb' ha ha' (by linarith)
    have e : (a-b)^2=(b-a)^2 := by ring
    rw [abs_sub_comm,e]; exact this
  set d := (a-b)/2
  set m := (a+b)/2
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hd1 : d ≤ π/2 := by simp only [d]; linarith
  have e : cos a-cos b=-2*sin m*sin d := by
    have e1 : a=m+d := by simp only [m,d]; ring
    have e2 : b=m-d := by simp only [m,d]; ring
    rw [e1,e2,cos_add,cos_sub]; ring
  have hsd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
  have hsm : sin d ≤ sin m := sin_ge_of_mem hd0 hd1 (by simp only [m,d]; linarith) (by simp only [m,d]; linarith)
  have hj : 2/π*d ≤ sin d := mul_le_sin hd0 hd1
  rw [e,abs_mul,abs_mul,abs_of_nonneg hsd,abs_of_nonneg (hsd.trans hsm)]
  have hpi := pi_pos
  have h0 : 0 ≤ 2/π*d := by positivity
  have h2 : (2/π*d)^2 ≤ sin d*sin m := by
    rw [sq]; exact mul_le_mul hj (hj.trans hsm) h0 hsd
  have h3 : 2*(a-b)^2/π^2=2*(2/π*d)^2 := by simp only [d]; field_simp
  rw [h3,abs_neg,abs_two]
  nlinarith

theorem card_diam (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D) (h : ∀ x ∈ S,∀ y ∈ S,|(x:ℝ)-y| ≤ D) :
    (S.card:ℝ) ≤ D+1 := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]; linarith
  set a := S.min' hS
  have hsub : S ⊆ Icc a (a+⌊D⌋₊) := by
    intro x hx
    have hax : a ≤ x := S.min'_le x hx
    have := h x hx a (S.min'_mem hS)
    rw [abs_le] at this
    simp only [mem_Icc]
    refine ⟨hax,?_⟩
    have : ((x-a:ℕ):ℝ) ≤ D := by push_cast [hax]; linarith
    have := Nat.le_floor this
    omega
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  have hf := Nat.floor_le hD
  have : (S.card:ℝ) ≤ ((a+⌊D⌋₊+1-a : ℕ):ℝ) := by exact_mod_cast this
  rw [show a+⌊D⌋₊+1-a=⌊D⌋₊+1 by omega] at this
  push_cast at this
  linarith

/-- **Counting the normal angles in a window.** -/
theorem angle_count {N : ℕ} (hN : 0<N) {c ν W δ μ σ : ℝ} (hν : 0<ν) (hc : ν^2 ≤ c-2) (hW : c+2 ≤ W^2)
    (hW0 : 0 ≤ W) (hδ : 0 ≤ δ) (hσ : σ^2=1) :
    ((range N).filter fun h => |σ*Real.sqrt (c-2*cos (ang N h))-μ| ≤ δ).card ≤ N*Real.sqrt (δ*W)+1 := by
  apply card_diam _ (by positivity)
  intro x hx y hy
  simp only [mem_filter,mem_range] at hx hy
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  set f : ℕ → ℝ := fun h => Real.sqrt (c-2*cos (ang N h))
  have hpos : ∀ h,ν^2 ≤ c-2*cos (ang N h) := fun h => by nlinarith [cos_le_one (ang N h)]
  have hup : ∀ h,c-2*cos (ang N h) ≤ W^2 := fun h => by nlinarith [cos_le_one (ang N h),neg_one_le_cos (ang N h)]
  have hf0 : ∀ h,0 ≤ f h := fun h => Real.sqrt_nonneg _
  have hfW : ∀ h,f h ≤ W := fun h => by
    simp only [f]; rw [Real.sqrt_le_left hW0]; exact hup h
  have hfsq : ∀ h,f h^2=c-2*cos (ang N h) := fun h => Real.sq_sqrt (by nlinarith [hpos h,sq_nonneg ν])
  have hdiff : |f x-f y| ≤ 2*δ := by
    have h1 := hx.2; have h2 := hy.2
    have : |σ*(f x-f y)| ≤ 2*δ := by
      have := abs_sub_le (σ*f x) μ (σ*f y)
      rw [abs_sub_comm μ] at this
      calc |σ*(f x-f y)|=|σ*f x-σ*f y| := by ring_nf
        _ ≤ _ := this.trans (by linarith)
    have hs1 : |σ|=1 := by
      have := (sq_eq_sq_iff_abs_eq_abs σ 1).mp (by rw [hσ]; norm_num)
      rwa [abs_one] at this
    rwa [abs_mul,hs1,one_mul] at this
  have hcos : |cos (ang N x)-cos (ang N y)| ≤ 2*δ*W := by
    have e : cos (ang N x)-cos (ang N y)=(f y^2-f x^2)/2 := by rw [hfsq,hfsq]; ring
    rw [e,abs_div,abs_two]
    have : f y^2-f x^2=(f y-f x)*(f y+f x) := by ring
    rw [this,abs_mul,abs_of_nonneg (add_nonneg (hf0 y) (hf0 x)),abs_sub_comm]
    have := mul_le_mul hdiff (add_le_add (hfW y) (hfW x)) (add_nonneg (hf0 y) (hf0 x)) (by positivity)
    linarith
  have hang : ∀ h,h<N → 0 ≤ ang N h ∧ ang N h ≤ π := by
    intro h hh
    simp only [ang]
    constructor
    · positivity
    · rw [div_le_iff₀ hNr]
      have : (h:ℝ) ≤ N := by exact_mod_cast hh.le
      nlinarith [pi_pos]
  have hg := cos_gap (hang x hx.1).1 (hang x hx.1).2 (hang y hy.1).1 (hang y hy.1).2
  have hpi := pi_pos
  have e2 : ang N x-ang N y=π*((x:ℝ)-y)/N := by simp only [ang]; ring
  rw [e2] at hg
  have h4 : ((x:ℝ)-y)^2 ≤ N^2*(δ*W) := by
    have : 2*(π*((x:ℝ)-y)/N)^2/π^2=2*((x:ℝ)-y)^2/N^2 := by field_simp
    rw [this] at hg
    have h5 : 2*((x:ℝ)-y)^2/N^2 ≤ 2*δ*W := hg.trans hcos
    rw [div_le_iff₀ (by positivity)] at h5
    nlinarith
  rw [show (N:ℝ)*Real.sqrt (δ*W)=Real.sqrt (N^2*(δ*W)) by
    rw [Real.sqrt_mul (sq_nonneg (N:ℝ)),Real.sqrt_sq hNr.le]]
  exact Real.abs_le_sqrt h4

end

end SlabHeat3D.CosBasis
