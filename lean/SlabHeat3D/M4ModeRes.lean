import SlabHeat3D.M4ModeNonres

/-!
# M4: one transverse mode near resonance, both faces (le:dir-face, third line)

directional.tex, proof of le:dir-face: "recur from each face to the middle; ... the `D_κ`-weighted
norm [is bounded] by the face momenta and the full right-hand side."

From [mode_forward]: if the roots of `ρ²-λρ+1` are at most `e^a` and the source grows at most like
`e^{b·depth}`, then `e^{-κ·depth}|p_l|` decays like `e^{-(κ-2a-b)·depth}`, recurring from the
nearer face.
-/

namespace SlabHeat3D
open Finset

noncomputable section

/-- The forward constant. -/
def fwdK (a : ℝ) : ℝ := 1+2*Real.exp a/(1-Real.exp (-a))+2/(1-Real.exp (-a))+2/(1-Real.exp (-a))^2

/-- **Recurring from the face `0`.** -/
theorem mode_fwd {N : ℕ} {ρ ρ' lam : ℂ} {a η b κ Rw : ℝ} (ha : 0<a) (hρρ : ρ*ρ'=1) (hsum : ρ+ρ'=lam)
    (hρ : ‖ρ‖ ≤ Real.exp a) (hρ' : ‖ρ'‖ ≤ Real.exp a) (hη0 : 0 ≤ η) (hη : η ≤ (1-Real.exp (-a))^2/2)
    (hb : 0 ≤ b) (hR : 0 ≤ Rw) (p e r : ℕ → ℂ) (he : ∀ l,‖e l‖ ≤ η)
    (hrec : ∀ l,1 ≤ l → l+1 ≤ N → lam*p l=p (l+1)+p (l-1)-e l*p l+r l)
    (hr : ∀ l ≤ N,‖r l‖ ≤ Rw*Real.exp (b*l)) :
    ∀ L ≤ N,Real.exp (-κ*L)*‖p L‖ ≤ fwdK a*(‖p 0‖+‖p 1‖+Rw)*Real.exp (-(κ-2*a-b)*L) := by
  intro L hL
  set c := 1-Real.exp (-a)
  have hc : 0<c := by have := Real.exp_lt_one_iff.mpr (by linarith : -a<0); simp only [c]; linarith
  have hG : 0 ≤ Rw*Real.exp (b*L) := by positivity
  have hf := mode_forward ha hρρ hρ hρ' hη0 hη hG p L (fun l hl => by
    rw [hsum]
    have h := hrec (l+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h
    have e' : p (l+2)-lam*p (l+1)+p l=e (l+1)*p (l+1)-r (l+1) := by
      rw [h]; ring_nf
    rw [e']
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)
    · refine (hr (l+1) (by omega)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR)
      have : ((l+1:ℕ):ℝ) ≤ L := by exact_mod_cast (by omega : l+1 ≤ L)
      nlinarith) L le_rfl
  have hq : ‖p 1-ρ'*p 0‖ ≤ ‖p 1‖+Real.exp a*‖p 0‖ := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hρ' (norm_nonneg _)
  have hX : ‖p 0‖+2/c*(‖p 1-ρ'*p 0‖+Rw*Real.exp (b*L)/c) ≤
      fwdK a*(‖p 0‖+‖p 1‖+Rw)*Real.exp (b*L) := by
    have hbL : 1 ≤ Real.exp (b*L) := Real.one_le_exp (by positivity)
    have h2c : 0 ≤ 2/c := by positivity
    have e1 : 2/c*(‖p 1-ρ'*p 0‖+Rw*Real.exp (b*L)/c) ≤ 2/c*(‖p 1‖+Real.exp a*‖p 0‖)+2/c^2*Rw*Real.exp (b*L) := by
      have := mul_le_mul_of_nonneg_left hq h2c
      have e : 2/c*(‖p 1-ρ'*p 0‖+Rw*Real.exp (b*L)/c)=2/c*‖p 1-ρ'*p 0‖+2/c^2*Rw*Real.exp (b*L) := by
        field_simp
      rw [e]; linarith
    have hK : fwdK a=1+2*Real.exp a/c+2/c+2/c^2 := rfl
    rw [hK]
    have hp0 := norm_nonneg (p 0); have hp1 := norm_nonneg (p 1)
    have hea := (Real.exp_pos a).le
    have t1 : 0 ≤ 2*Real.exp a/c := by positivity
    have t3 : 0 ≤ 2/c^2 := by positivity
    have : 2/c*(Real.exp a*‖p 0‖)=2*Real.exp a/c*‖p 0‖ := by ring
    nlinarith [mul_nonneg (mul_nonneg t1 hp0) (by linarith : 0 ≤ Real.exp (b*L)-1),
      mul_nonneg (mul_nonneg h2c hp1) (by linarith : 0 ≤ Real.exp (b*L)-1),
      mul_nonneg (mul_nonneg t3 hR) (by linarith : 0 ≤ Real.exp (b*L)-1),
      mul_nonneg hp0 (by linarith : 0 ≤ Real.exp (b*L)-1),
      mul_nonneg (mul_nonneg t1 hp1) (by linarith : 0 ≤ Real.exp (b*L)),
      mul_nonneg (mul_nonneg t1 hR) (by linarith : 0 ≤ Real.exp (b*L)),
      mul_nonneg (mul_nonneg h2c hp0) (by linarith : 0 ≤ Real.exp (b*L)),
      mul_nonneg (mul_nonneg h2c hR) (by linarith : 0 ≤ Real.exp (b*L)),
      mul_nonneg (mul_nonneg t3 hp0) (by linarith : 0 ≤ Real.exp (b*L)),
      mul_nonneg (mul_nonneg t3 hp1) (by linarith : 0 ≤ Real.exp (b*L)),
      mul_nonneg hp1 (by linarith : 0 ≤ Real.exp (b*L)),mul_nonneg hR (by linarith : 0 ≤ Real.exp (b*L))]
  have e2 : Real.exp (-κ*L)*(Real.exp (b*L)*Real.exp (2*a*L))=Real.exp (-(κ-2*a-b)*L) := by
    rw [← Real.exp_add,← Real.exp_add]; ring_nf
  calc Real.exp (-κ*L)*‖p L‖ ≤ Real.exp (-κ*L)*((fwdK a*(‖p 0‖+‖p 1‖+Rw)*Real.exp (b*L))*Real.exp (2*a*L)) :=
        mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by rw [← e2]; ring

theorem mdepth_le_left (N l : ℕ) : mdepth N l ≤ l := min_le_left _ _

/-- `∑_{l≤N}x^{depth l}≤2/(1-x)` for `0≤x<1`. -/
theorem depth_geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x<1) (N : ℕ) :
    ∑ l ∈ range (N+1),x^(mdepth N l) ≤ 2/(1-x) := by
  have hg : ∑ l ∈ range (N+1),x^l ≤ 1/(1-x) := by
    rw [geom_sum_eq hx1.ne]
    have : 0 ≤ x^(N+1) := pow_nonneg hx0 _
    have h1 : x-1 ≠ 0 := sub_ne_zero.mpr hx1.ne
    have h2 : 1-x ≠ 0 := sub_ne_zero.mpr hx1.ne'
    rw [show (x^(N+1)-1)/(x-1)=(1-x^(N+1))/(1-x) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hr : ∑ l ∈ range (N+1),x^(N-l)=∑ l ∈ range (N+1),x^l := by
    rw [← sum_range_reflect]; refine sum_congr rfl fun l hl => ?_
    have := mem_range.mp hl; congr 1; omega
  calc ∑ l ∈ range (N+1),x^(mdepth N l) ≤ ∑ l ∈ range (N+1),(x^l+x^(N-l)) := by
        refine sum_le_sum fun l _ => ?_
        unfold mdepth
        rcases le_total l (N-l) with h | h
        · rw [min_eq_left h]; have := pow_nonneg hx0 (N-l); linarith
        · rw [min_eq_right h]; have := pow_nonneg hx0 l; linarith
    _ ≤ 2/(1-x) := by rw [sum_add_distrib,hr]; linarith [show 2/(1-x)=1/(1-x)+1/(1-x) by ring]

/-- **One transverse mode near resonance.** If the roots of `ρ²-λρ+1` are at most `e^a`, the
perturbation is at most `η≤(1-e^{-a})²/2`, the source satisfies `|r_l|≤R_we^{b·depth l}`, and
`μ=κ-2a-b>0`, then
`∑e^{-2κ·depth}|p|²≤K_a²(|p_0|+|p_1|+|p_{N-1}|+|p_N|+R_w)²·2/(1-e^{-2μ})`. -/
theorem mode_res {N : ℕ} {ρ ρ' lam : ℂ} {a η b κ Rw : ℝ} (ha : 0<a) (hρρ : ρ*ρ'=1) (hsum : ρ+ρ'=lam)
    (hρ : ‖ρ‖ ≤ Real.exp a) (hρ' : ‖ρ'‖ ≤ Real.exp a) (hη0 : 0 ≤ η) (hη : η ≤ (1-Real.exp (-a))^2/2)
    (hb : 0 ≤ b) (hμ : 0<κ-2*a-b) (hR : 0 ≤ Rw) (p e r : ℕ → ℂ) (he : ∀ l,‖e l‖ ≤ η)
    (hrec : ∀ l,1 ≤ l → l+1 ≤ N → lam*p l=p (l+1)+p (l-1)-e l*p l+r l)
    (hr : ∀ l ≤ N,‖r l‖ ≤ Rw*Real.exp (b*mdepth N l)) :
    ∑ l ∈ range (N+1),mwt κ N l^2*‖p l‖^2 ≤
      fwdK a^2*(‖p 0‖+‖p 1‖+‖p (N-1)‖+‖p N‖+Rw)^2*(2/(1-Real.exp (-2*(κ-2*a-b)))) := by
  set μ := κ-2*a-b
  set D := ‖p 0‖+‖p 1‖+‖p (N-1)‖+‖p N‖+Rw
  have hK : 0 ≤ fwdK a := by
    have : 0<1-Real.exp (-a) := by have := Real.exp_lt_one_iff.mpr (by linarith : -a<0); linarith
    unfold fwdK; positivity
  have hD : 0 ≤ D := by positivity
  -- forward from face `0`
  have hf := mode_fwd (κ:=κ) ha hρρ hsum hρ hρ' hη0 hη hb hR p e r he hrec (fun l hl =>
    (hr l hl).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast mdepth_le_left N l) hb)) hR))
  -- forward from face `N`
  have hb' := mode_fwd (N:=N) (κ:=κ) ha hρρ hsum hρ hρ' hη0 hη hb hR (fun l => p (N-l)) (fun l => e (N-l))
    (fun l => r (N-l)) (fun l => he _) (fun l h1 h2 => by
      have h := hrec (N-l) (by omega) (by omega)
      simp only
      rw [show N-(l+1)=N-l-1 by omega,show N-(l-1)=N-l+1 by omega]; rw [h]; ring)
    (fun l hl => (hr (N-l) (by omega)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show mdepth N (N-l) ≤ l by unfold mdepth; omega)) hb)) hR))
  have hpt : ∀ l ∈ range (N+1),mwt κ N l^2*‖p l‖^2 ≤ (fwdK a^2*D^2)*(Real.exp (-2*μ))^(mdepth N l) := by
    intro l hl
    have hlN := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have key : mwt κ N l*‖p l‖ ≤ fwdK a*D*Real.exp (-μ*(mdepth N l:ℝ)) := by
      unfold mwt
      rcases le_total l (N-l) with h | h
      · have hd : mdepth N l=l := min_eq_left h
        rw [hd]
        refine (hf l hlN).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (Real.exp_pos _).le)
        simp only [D]; linarith [norm_nonneg (p (N-1)),norm_nonneg (p N)]
      · have hd : mdepth N l=N-l := min_eq_right h
        rw [hd]
        have := hb' (N-l) (by omega)
        simp only [Nat.sub_sub_self hlN,Nat.sub_zero] at this
        refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (Real.exp_pos _).le)
        simp only [D]; linarith [norm_nonneg (p 0),norm_nonneg (p 1)]
    have h0 : 0 ≤ mwt κ N l*‖p l‖ := mul_nonneg (mwt_pos κ N l).le (norm_nonneg _)
    have e : (Real.exp (-2*μ))^(mdepth N l)=(Real.exp (-μ*(mdepth N l:ℝ)))^2 := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; ring_nf
    rw [e,← mul_pow,← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ h0 key 2
  have hx1 : Real.exp (-2*μ)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc _ ≤ ∑ l ∈ range (N+1),(fwdK a^2*D^2)*(Real.exp (-2*μ))^(mdepth N l) := sum_le_sum hpt
    _ = fwdK a^2*D^2*∑ l ∈ range (N+1),(Real.exp (-2*μ))^(mdepth N l) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (depth_geom_le (Real.exp_pos _).le hx1 N) (by positivity)

theorem mwt_anti {b κ : ℝ} (hbk : b ≤ κ) (N l : ℕ) : mwt κ N l ≤ mwt b N l :=
  Real.exp_le_exp.mpr (by have : (0:ℝ) ≤ mdepth N l := Nat.cast_nonneg _; nlinarith)

set_option maxHeartbeats 1000000 in
/-- **One transverse mode, the depth-weighted bound** (le:dir-face, third line, scalar form). For
every `κ>0` there are `b>0`, `η₀>0` and `C` such that, for every `N`, every complex `λ`, every
perturbation `|e_l|≤η₀` and every solution of the interior recursion
`λp_l=p_{l+1}+p_{l-1}-e_lp_l+r_l`,
`∑e^{-2κ·depth}|p|²≤C(|p_0|²+|p_1|²+|p_{N-1}|²+|p_N|²+∑e^{-2b·depth}|r|²)`.
The resonant case recurs from each face; the other has `λ` away from `[-2,2]`. -/
theorem mode_weighted {κ : ℝ} (hκ : 0<κ) :
    ∃ b>0,b ≤ κ ∧ ∃ η₀>0,∃ C ≥ 0,∀ (N : ℕ) (lam : ℂ) (p e r : ℕ → ℂ),(∀ l,‖e l‖ ≤ η₀) →
      (∀ l,1 ≤ l → l+1 ≤ N → lam*p l=p (l+1)+p (l-1)-e l*p l+r l) →
      ∑ l ∈ range (N+1),mwt κ N l^2*‖p l‖^2 ≤
        C*(‖p 0‖^2+‖p 1‖^2+‖p (N-1)‖^2+‖p N‖^2+∑ l ∈ range (N+1),mwt b N l^2*‖r l‖^2) := by
  set a := κ/8
  have ha : 0<a := by positivity
  set δ := 2*Real.cosh a-2
  have hδ : 0<δ := by
    have := Real.cosh_pos a
    have h1 : 1<Real.cosh a := by
      rw [Real.cosh_eq]
      have h2 : Real.exp a*Real.exp (-a)=1 := by rw [← Real.exp_add]; simp
      have h3 : 1<Real.exp a := Real.one_lt_exp_iff.mpr ha
      nlinarith [Real.exp_pos (-a),sq_nonneg (Real.exp a-1)]
    simp only [δ]; linarith
  set c := 1-Real.exp (-a)
  have hc : 0<c := by have := Real.exp_lt_one_iff.mpr (by linarith : -a<0); simp only [c]; linarith
  set b := min (κ/4) (Real.log (1+δ/7))
  have hb : 0<b := lt_min (by positivity) (Real.log_pos (by linarith))
  have hbk : b ≤ κ := (min_le_left _ _).trans (by linarith)
  have heb : Real.exp b-1 ≤ δ/7 := by
    have := Real.exp_le_exp.mpr (min_le_right (κ/4) (Real.log (1+δ/7)))
    rw [Real.exp_log (by linarith)] at this; linarith
  have heb0 : 0 ≤ Real.exp b-1 := by linarith [Real.one_le_exp hb.le]
  set η₀ := min (c^2/2) (δ/5)
  have hη₀ : 0<η₀ := lt_min (by positivity) (by positivity)
  set μ := κ-2*a-b
  have hμ : κ/2 ≤ μ := by have := min_le_left (κ/4) (Real.log (1+δ/7)); simp only [μ,a]; linarith
  set Cr := fwdK a^2*5*(2/(1-Real.exp (-κ)))
  have hK : 0 ≤ fwdK a := by unfold fwdK; positivity
  have hek : Real.exp (-κ)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hCr : 0 ≤ Cr := by have : 0<1-Real.exp (-κ) := by linarith
                          positivity
  refine ⟨b,hb,hbk,η₀,hη₀,Cr+(12+δ^2)/δ^2,by positivity,?_⟩
  intro N lam p e r he hrec
  set Rr := ∑ l ∈ range (N+1),mwt b N l^2*‖r l‖^2
  set P := ‖p 0‖^2+‖p 1‖^2+‖p (N-1)‖^2+‖p N‖^2
  have hP : 0 ≤ P := by positivity
  have hRr : 0 ≤ Rr := sum_nonneg fun _ _ => by positivity
  obtain ⟨ρ,ρ',hρρ,hsum,hρ1⟩ := roots_exist lam
  by_cases hres : ‖ρ‖ ≤ Real.exp a
  · -- resonant
    have hρ' : ‖ρ'‖ ≤ Real.exp a := by
      have : ‖ρ‖*‖ρ'‖=1 := by rw [← norm_mul,hρρ,norm_one]
      have : ‖ρ'‖ ≤ 1 := by nlinarith [norm_nonneg ρ']
      exact this.trans (Real.one_le_exp ha.le)
    have hrw : ∀ l ≤ N,‖r l‖ ≤ Real.sqrt Rr*Real.exp (b*mdepth N l) := by
      intro l hl
      have h1 : (mwt b N l*‖r l‖)^2 ≤ Rr := by
        rw [mul_pow]; exact single_le_sum (f := fun l => mwt b N l^2*‖r l‖^2)
          (fun _ _ => by positivity) (mem_range.mpr (by omega))
      have h2 : mwt b N l*‖r l‖ ≤ Real.sqrt Rr := Real.le_sqrt_of_sq_le h1
      have h3 : mwt b N l*Real.exp (b*mdepth N l)=1 := by
        unfold mwt; rw [← Real.exp_add]; simp
      have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (b*mdepth N l)).le
      calc ‖r l‖=mwt b N l*‖r l‖*Real.exp (b*mdepth N l) := by rw [mul_comm (mwt b N l),mul_assoc,h3,mul_one]
        _ ≤ _ := h4
    have h := mode_res ha hρρ hsum hres hρ' hη₀.le (min_le_left _ _)
      hb.le (lt_of_lt_of_le (by positivity) hμ) (Real.sqrt_nonneg _) p e r he hrec hrw
    have hD : (‖p 0‖+‖p 1‖+‖p (N-1)‖+‖p N‖+Real.sqrt Rr)^2 ≤ 5*(P+Rr) := by
      have := Real.sq_sqrt hRr
      nlinarith [sq_nonneg (‖p 0‖-‖p 1‖),sq_nonneg (‖p 0‖-‖p (N-1)‖),sq_nonneg (‖p 0‖-‖p N‖),
        sq_nonneg (‖p 0‖-Real.sqrt Rr),sq_nonneg (‖p 1‖-‖p (N-1)‖),sq_nonneg (‖p 1‖-‖p N‖),
        sq_nonneg (‖p 1‖-Real.sqrt Rr),sq_nonneg (‖p (N-1)‖-‖p N‖),sq_nonneg (‖p (N-1)‖-Real.sqrt Rr),
        sq_nonneg (‖p N‖-Real.sqrt Rr)]
    have hgeo : 2/(1-Real.exp (-2*μ)) ≤ 2/(1-Real.exp (-κ)) := by
      have : Real.exp (-2*μ) ≤ Real.exp (-κ) := Real.exp_le_exp.mpr (by linarith)
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hK2 : 0 ≤ fwdK a^2 := sq_nonneg _
    calc _ ≤ _ := h
      _ ≤ fwdK a^2*(5*(P+Rr))*(2/(1-Real.exp (-κ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hD hK2) hgeo (by
            have : Real.exp (-2*μ)<1 := Real.exp_lt_one_iff.mpr (by linarith)
            have : 0<1-Real.exp (-2*μ) := by linarith
            positivity) (by positivity)
      _ = Cr*(P+Rr) := by ring
      _ ≤ _ := by have : 0 ≤ (12+δ^2)/δ^2*(P+Rr) := by positivity
                  nlinarith
  · -- away from resonance
    have hd : ∀ x : ℝ,|x| ≤ 2 → δ ≤ ‖lam-x‖ := fun x hx => by
      have := seg_dist ha.le hρρ (not_le.mp hres) hx; rwa [hsum] at this
    have hsm : 6*(2*(Real.exp b-1)^2+η₀^2) ≤ δ^2/2 := by
      have h1 : η₀ ≤ δ/5 := min_le_right _ _
      have : (Real.exp b-1)^2 ≤ (δ/7)^2 := pow_le_pow_left₀ heb0 heb 2
      have : η₀^2 ≤ (δ/5)^2 := pow_le_pow_left₀ hη₀.le h1 2
      nlinarith
    have h := mode_nonres hδ.le hd hb.le hη₀.le hsm p e r he hrec
    have hmono : ∑ l ∈ range (N+1),mwt κ N l^2*‖p l‖^2 ≤ ∑ l ∈ range (N+1),mwt b N l^2*‖p l‖^2 :=
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mwt_pos κ N l).le
        (mwt_anti hbk N l) 2) (sq_nonneg _)
    have hδ2 : 0<δ^2 := by positivity
    have hS : ∑ l ∈ range (N+1),mwt b N l^2*‖p l‖^2 ≤ (12+δ^2)/δ^2*(P+Rr) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ2]
      have h0 : ‖p 0‖^2+‖p N‖^2 ≤ P := by
        have := sq_nonneg ‖p 1‖; have := sq_nonneg ‖p (N-1)‖
        show _ ≤ ‖p 0‖^2+‖p 1‖^2+‖p (N-1)‖^2+‖p N‖^2; linarith
      have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : (0:ℝ) ≤ 12+δ^2)
      have h2 : 12*Rr ≤ (12+δ^2)*Rr := by nlinarith
      have h3 : δ^2*∑ l ∈ range (N+1),mwt b N l^2*‖p l‖^2=(∑ l ∈ range (N+1),mwt b N l^2*‖p l‖^2)*δ^2 := by ring
      rw [← h3]; linarith
    calc _ ≤ _ := hmono
      _ ≤ _ := hS
      _ ≤ _ := by have : 0 ≤ Cr*(P+Rr) := by positivity
                  nlinarith

end
end SlabHeat3D
