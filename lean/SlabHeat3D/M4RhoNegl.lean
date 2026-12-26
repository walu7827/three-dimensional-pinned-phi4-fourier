import SlabHeat3D.M4LevelRemNegl

/-!
# M4: the insertion error `ρ` of the level inequality is negligible

`ρ=j\sum|a|\,(j((ε_{root}+Q e^{2Hκ}e^{-τ_0R})(2H)‖Z‖+2(2R+2)m_L))+j(B_d+T^{-2})H‖𝖩_jZ‖`
(`gr_shift_leg`, used in `level_slab`). Along slab sequences choose the cut
`R=⌈(2Hκ+\log n)/τ_0⌉`, so that `e^{2Hκ}e^{-τ_0R}\le1/n` (`rgCut_spec`); `R` is coarse when `H` is
(`coarse_rgCut`, with `\log n` coarse, `coarse_log`). With `ε_{root}=O(ε)`, the layer bound `m_L` and
`‖𝖩_jZ‖` negligible (`negl_layerB`, `negl_cper`) and `j,\sum|a|,H,‖Z‖` coarse, `ρ` is negligible
(`negl_rhoB`). This covers both the fixed cutoff `T` of `level_slab` and the cutoff `T_*` of the
test, where `H,\sum|a|\le T_*^{C_0}` are coarse (`coarse_Tstar`).
-/

namespace SlabHeat3D
open Filter Topology

/-- The bound `ρ` of `gr_shift_leg`. -/
noncomputable def rhoB (j : ℕ) (sa H rC Q κ τ₀ R mL Bd T Cp F : ℝ) : ℝ :=
  j*sa*(j*((rC+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*mL))+j*(Bd+T^(-2:ℝ))*H*Cp

/-- The cut of `gr_shift_leg` along a sequence. -/
noncomputable def rgCut (H κ τ₀ : ℝ) (n : ℕ) : ℕ := ⌈(2*H*κ+Real.log n)/τ₀⌉₊

theorem rgCut_spec {H κ τ₀ : ℝ} (hτ : 0<τ₀) {n : ℕ} (hn : 0 < (n:ℝ)) :
    Real.exp (2*H*κ)*Real.exp (-τ₀*rgCut H κ τ₀ n) ≤ 1/n := by
  have h1 : (2*H*κ+Real.log n)/τ₀ ≤ rgCut H κ τ₀ n := Nat.le_ceil _
  have h2 : 2*H*κ+Real.log n ≤ τ₀*rgCut H κ τ₀ n := by
    rw [div_le_iff₀ hτ] at h1; linarith
  rw [← Real.exp_add,one_div,← Real.exp_log (inv_pos.2 hn),Real.log_inv]
  exact Real.exp_le_exp.2 (by linarith)

variable {nS : ℕ → ℕ}

theorem coarse_log (hn : Tendsto nS atTop atTop) : Coarse nS (fun k => Real.log (nS k)) := by
  intro c hc
  have h := (isLittleO_log_rpow_atTop hc).bound one_pos
  have ht : Tendsto (fun k => (nS k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [ht.eventually h,npos_eventually hn] with k hk h1
  have h0 : (0:ℝ) ≤ nS k := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h0 _),one_mul] at hk
  exact hk

theorem coarse_rgCut (hn : Tendsto nS atTop atTop) {HS : ℕ → ℝ} (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    {κ τ₀ : ℝ} (hκ : 0 ≤ κ) (hτ : 0<τ₀) : Coarse nS (fun k => (rgCut (HS k) κ τ₀ (nS k):ℝ)) := by
  refine ((((Coarse.const hn (2*κ/τ₀)).mul hn hH).add hn ((Coarse.const hn (1/τ₀)).mul hn (coarse_log hn))).add hn
    (Coarse.const hn 1)).mono ?_
  filter_upwards [npos_eventually hn] with k hk
  have hl : 0 ≤ Real.log (nS k) := Real.log_nonneg hk
  have h1 : (rgCut (HS k) κ τ₀ (nS k):ℝ) ≤ (2*HS k*κ+Real.log (nS k))/τ₀+1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by have := hH0 k; positivity) hτ.le)).le
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by have := hH0 k; positivity)]
  have e : (2*HS k*κ+Real.log (nS k))/τ₀+1=2*κ/τ₀*HS k+1/τ₀*Real.log (nS k)+1 := by field_simp
  linarith

/-- **`ρ` is negligible along slab sequences.** -/
theorem negl_rhoB (hn : Tendsto nS atTop atTop) {ν : ℝ} (jS : ℕ → ℕ) (hj : Coarse nS (fun k => (jS k:ℝ)))
    {saS HS FS mLS CpS TS εS : ℕ → ℝ} {Q κ τ₀ Bd ℓ1 : ℝ} (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hτ : 0<τ₀) (hBd : 0 ≤ Bd)
    (hℓ : 0 ≤ ℓ1) (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1)
    (hsa0 : ∀ k,0 ≤ saS k) (hsa : Coarse nS saS) (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    (hF0 : ∀ k,0 ≤ FS k) (hF : Coarse nS FS) (hmL : Negl nS mLS) (hCp : Negl nS CpS) (hT : ∀ k,1 ≤ TS k) :
    Negl nS (fun k => rhoB (jS k) (saS k) (HS k) (rootShiftC ν (εS k)) Q κ τ₀ (rgCut (HS k) κ τ₀ (nS k)) (mLS k) Bd
      (TS k) (CpS k) (FS k)) := by
  set Cr := 3*(1/ν^2)/(2*ν)
  have hr : ∀ k,rootShiftC ν (εS k)=Cr*εS k := fun k => by unfold rootShiftC; simp only [Cr]; ring
  have hR := coarse_rgCut hn hH0 hH hκ hτ
  set j := fun k => (jS k:ℝ)
  set R := fun k => (rgCut (HS k) κ τ₀ (nS k):ℝ)
  have pa : Negl nS (fun k => j k*saS k*(j k*(Cr*εS k*(2*HS k)*FS k))) :=
    ((negl_eps hn hℓ hnε).mul_coarse hn ((((hj.mul hn hsa).mul hn hj).mul hn (Coarse.const hn Cr)).mul hn
      ((Coarse.const hn 2).mul hn hH |>.mul hn hF))).mono (Eventually.of_forall fun k => le_of_eq (by
        congr 1; ring))
  have hinv : Negl nS (fun k => 1/(nS k:ℝ)) := by
    refine (negl_rpow (nS:=nS) 1 one_pos).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    rw [Real.rpow_neg_one,one_div]
  have pb : Negl nS (fun k => j k*saS k*(j k*(Q*Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k)*(2*HS k)*FS k))) := by
    refine (hinv.mul_coarse hn ((((hj.mul hn hsa).mul hn hj).mul hn (Coarse.const hn Q)).mul hn
      ((Coarse.const hn 2).mul hn hH |>.mul hn hF))).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    have h0 : (0:ℝ) < nS k := by linarith
    have hs := rgCut_spec (H:=HS k) (κ:=κ) hτ h0
    have hj0 : 0 ≤ j k := Nat.cast_nonneg _
    have hX : 0 ≤ j k*saS k*j k*Q*(2*HS k*FS k) := by
      have := hsa0 k; have := hH0 k; have := hF0 k; positivity
    have e1 : j k*saS k*(j k*(Q*Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k)*(2*HS k)*FS k))=
        (Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k))*(j k*saS k*j k*Q*(2*HS k*FS k)) := by ring
    have e2 : 1/(nS k:ℝ)*(j k*saS k*j k*Q*(2*HS k*FS k))=1/(nS k:ℝ)*(j k*saS k*j k*Q*((2*HS k)*FS k)) := by ring
    rw [e1,abs_of_nonneg (mul_nonneg (by positivity) hX),abs_of_nonneg (by positivity)]
    calc (Real.exp (2*HS k*κ)*Real.exp (-τ₀*R k))*(j k*saS k*j k*Q*(2*HS k*FS k)) ≤
          1/(nS k:ℝ)*(j k*saS k*j k*Q*(2*HS k*FS k)) := mul_le_mul_of_nonneg_right hs hX
      _ = _ := by ring
  have pc : Negl nS (fun k => j k*saS k*(j k*(2*(2*R k+2)*mLS k))) :=
    (hmL.mul_coarse hn (((hj.mul hn hsa).mul hn hj).mul hn ((Coarse.const hn 2).mul hn
      (((Coarse.const hn 2).mul hn hR).add hn (Coarse.const hn 2))))).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  have hBT : Coarse nS (fun k => Bd+TS k^(-2:ℝ)) := by
    refine (Coarse.const hn (Bd+1)).mono (Eventually.of_forall fun k => ?_)
    have h1 : TS k^(-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hT k) (by norm_num)
    have h0 : 0 ≤ TS k^(-2:ℝ) := Real.rpow_nonneg (by linarith [hT k]) _
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  have pd : Negl nS (fun k => j k*(Bd+TS k^(-2:ℝ))*HS k*CpS k) :=
    (hCp.mul_coarse hn ((hj.mul hn hBT).mul hn hH)).mono
      (Eventually.of_forall fun k => le_of_eq (by congr 1; ring))
  refine (((pa.add hn pb).add hn pc).add hn pd).mono (Eventually.of_forall fun k => le_of_eq ?_)
  congr 1
  unfold rhoB; rw [hr]; simp only [j,R]; ring

end SlabHeat3D
