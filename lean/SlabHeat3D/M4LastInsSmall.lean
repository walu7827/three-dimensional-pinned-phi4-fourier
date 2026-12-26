import SlabHeat3D.M4PolyExp
import SlabHeat3D.M4TestParams
import SlabHeat3D.M4CoarseInst

/-!
# M4: the last insertion is small on the scale of (weak)

The first part of `last_ins_le` with the bound `Y\le a'/b'(e^{b'B}-1)` of `slab_coarse_Y`:
`4b_0σ^jp\,2^{-P_*}(a'/b')(e^{b'B}-1)`, with `p=jB_d` (`ins_coarse`), `b'=2(b_0γ+1/2)+5b_0p+b_0+1`,
`γ\le C_γj` (the return kernel in the plain norm), `|a'|\le A_0`, `0\le B\le k`, `j=2i+4`,
`i\le C_2(1+k)`. Every factor is `e^{C(1+k)^2}` and `P_*\ge k^8/4` (`Pstar_ge`), so it is
`ExpSmall` (`expSmall_lastIns`): growing.tex "`\sup_i‖b_0\mathcal P_{j_i}Z_{i,P_*}‖\le e^{-cP_*}`".
-/

namespace SlabHeat3D
open Filter Topology

theorem Pstar_ge (n : ℕ) : (cutDegree n:ℝ)^8/4 ≤ Pstar n := by
  have h := half_le_cutU n
  have h2 : (1/4:ℝ) ≤ cutU n^2 := by nlinarith
  have hk : 0 ≤ (cutDegree n:ℝ)^8 := by positivity
  calc ((cutDegree n:ℝ)^8/4 : ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2 := by nlinarith
    _ ≤ (Pstar n:ℝ) := Nat.le_ceil _

variable {nS : ℕ → ℕ}

/-- **The last insertion is `ExpSmall`.** -/
theorem expSmall_lastIns (hn : Tendsto nS atTop atTop) (iS : ℕ → ℕ) {C2 Cγ b0 σ Bd A0 : ℝ}
    (hC2 : 0 ≤ C2) (hCγ : 0 ≤ Cγ) (hb0 : 0 ≤ b0) (hBd : 0 ≤ Bd) (hA0 : 0 ≤ A0)
    (hi : ∀ᶠ k in atTop,(iS k:ℝ) ≤ C2*(1+(cutDegree (nS k):ℝ))) {γS aS BS : ℕ → ℝ}
    (hγ0 : ∀ k,0 ≤ γS k) (hγ : ∀ᶠ k in atTop,γS k ≤ Cγ*((2*iS k+4:ℕ):ℝ)) (ha : ∀ᶠ k in atTop,|aS k| ≤ A0)
    (hB0 : ∀ k,0 ≤ BS k) (hB : ∀ᶠ k in atTop,BS k ≤ cutDegree (nS k)) :
    ExpSmall nS (fun k =>
      let j : ℝ := ((2*iS k+4:ℕ):ℝ)
      let p := j*Bd
      let b' := 2*(b0*γS k+1/2)+5*(b0*p)+b0+1
      4*b0*σ^(2*iS k+4)*(p*((2:ℝ)^(-(Pstar (nS k):ℤ))*(aS k/b'*(Real.exp (b'*BS k)-1))))) := by
  set Aj := 2*C2+4
  have hAj : 0 ≤ Aj := by positivity
  have hj : ∀ᶠ k in atTop,((2*iS k+4:ℕ):ℝ) ≤ Aj*(1+(cutDegree (nS k):ℝ)) := by
    filter_upwards [hi] with k hk
    have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))
    push_cast; nlinarith
  -- the factors
  have fσ : PolyExp nS 2 (fun k => σ^(2*iS k+4)) := by
    refine (polyExp_exp (g := fun k => (abs σ)*((2*iS k+4:ℕ):ℝ)) (C:=(abs σ)*Aj) (a:=2) (by positivity) ?_).mono ?_
    · filter_upwards [hj] with k hk
      have x1 : 1 ≤ 1+(cutDegree (nS k):ℝ) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
      have : Aj*(1+(cutDegree (nS k):ℝ)) ≤ Aj*(1+(cutDegree (nS k):ℝ))^2 := by nlinarith
      calc (abs σ)*((2*iS k+4:ℕ):ℝ) ≤ (abs σ)*(Aj*(1+(cutDegree (nS k):ℝ))) := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ ≤ _ := by nlinarith [abs_nonneg σ]
    · refine Eventually.of_forall fun k => ?_
      rw [abs_pow,abs_of_pos (Real.exp_pos _)]
      calc (abs σ)^(2*iS k+4) ≤ (1+(abs σ))^(2*iS k+4) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        _ ≤ (Real.exp (abs σ))^(2*iS k+4) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (abs σ)]) _
        _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have fp : PolyExp nS 2 (fun k => ((2*iS k+4:ℕ):ℝ)*Bd) := by
    refine (polyExp_poly (a:=1) (C:=Aj*Bd) (by positivity) ?_).deg (by norm_num)
    filter_upwards [hj] with k hk
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg hBd,pow_one]
    nlinarith
  have hb1 : ∀ k,1 ≤ 2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1 := fun k => by
    have := hγ0 k; have : 0 ≤ b0*(((2*iS k+4:ℕ):ℝ)*Bd) := by positivity
    have : 0 ≤ b0*γS k := mul_nonneg hb0 (hγ0 k)
    linarith
  set Ab := (2*b0*Cγ+5*b0*Bd)*Aj+b0+2
  have hAb : 0 ≤ Ab := by positivity
  have hb' : ∀ᶠ k in atTop,2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1 ≤ Ab*(1+(cutDegree (nS k):ℝ)) := by
    filter_upwards [hj,hγ] with k hk hg
    have x1 : 1 ≤ 1+(cutDegree (nS k):ℝ) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
    have a1 : b0*γS k ≤ b0*Cγ*(Aj*(1+(cutDegree (nS k):ℝ))) := by
      calc b0*γS k ≤ b0*(Cγ*((2*iS k+4:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hg hb0
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hCγ) hb0
    have a2 : b0*(((2*iS k+4:ℕ):ℝ)*Bd) ≤ b0*Bd*(Aj*(1+(cutDegree (nS k):ℝ))) := by
      rw [mul_comm (((2*iS k+4:ℕ):ℝ)) Bd,← mul_assoc]; exact mul_le_mul_of_nonneg_left hk (by positivity)
    have : (b0+2)*1 ≤ (b0+2)*(1+(cutDegree (nS k):ℝ)) := mul_le_mul_of_nonneg_left x1 (by positivity)
    simp only [Ab]; nlinarith
  have fa : PolyExp nS 2 (fun k => aS k/(2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1)) := by
    refine (PolyExp.const 2 A0).mono ?_
    filter_upwards [ha] with k hk
    have h1 := hb1 k
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1 by linarith),
      abs_of_nonneg hA0]
    exact (div_le_self (abs_nonneg _) h1).trans hk
  have fe : PolyExp nS 2 (fun k => Real.exp ((2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1)*BS k)-1) := by
    refine (polyExp_exp (g := fun k => (2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1)*BS k) (C:=Ab) (a:=2)
      hAb ?_).mono ?_
    · filter_upwards [hb',hB] with k h1 h2
      have x0 : 0 ≤ (cutDegree (nS k):ℝ) := Nat.cast_nonneg _
      have := hb1 k
      calc _ ≤ Ab*(1+(cutDegree (nS k):ℝ))*(cutDegree (nS k):ℝ) :=
            mul_le_mul h1 h2 (hB0 k) (by positivity)
        _ ≤ _ := by nlinarith
    · refine Eventually.of_forall fun k => ?_
      have hx : 0 ≤ (2*(b0*γS k+1/2)+5*(b0*(((2*iS k+4:ℕ):ℝ)*Bd))+b0+1)*BS k :=
        mul_nonneg (by linarith [hb1 k]) (hB0 k)
      have h1 := Real.one_le_exp hx
      rw [abs_of_nonneg (by linarith),abs_of_pos (Real.exp_pos _)]
      linarith
  have hF := ((((PolyExp.const (nS:=nS) 2 (4*b0)).mul fσ).mul fp).mul fa).mul fe
  refine (expSmall_polyExp hn (a:=2) (by norm_num) hF (fun k => Pstar (nS k))
    (Eventually.of_forall fun k => Pstar_ge _)).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  ring

end SlabHeat3D
