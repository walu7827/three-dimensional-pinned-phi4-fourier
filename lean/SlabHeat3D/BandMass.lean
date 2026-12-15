import SlabHeat3D.BandGrid

/-! # M3, (stable): the last step on one momentum fibre

Paper (proof of (stable)): "For nonzero smooth `ψ` supported in `(-1,1)`
the two interior cutoffs give the multiplier `ψ(-2cos k₁)²` in the limit
`p→0`, by Lemma le:inner-band. This multiplier is bounded below in norm
on the unit sphere of the two-dimensional invariant space … Thus all the
mass vanishes, a contradiction."

On one fibre of small total momentum `p₁`, the two cutoffs
`m_p(k)=ψ(-2cos k₁)ψ(-2cos(p₁-k₁))` and the distance to `a+bΩ⁻¹` control
the whole mass, uniformly in fine grids.
-/

namespace SlabHeat3D
open MeasureTheory Set Real PacketTopology Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology

/-- The two interior cutoffs at total normal momentum `q`. -/
def bandPair (ψ : ℝ → ℝ) (q : WaveCircle) (w : SlabWave) : ℝ :=
  ψ (-2*(fourier 1 w.1).re)*ψ (-2*(fourier 1 (q-w.1)).re)

theorem fourier_neg_re (θ : WaveCircle) : (fourier 1 (-θ)).re=(fourier 1 θ).re := by
  rw [circle_cos_norm,circle_cos_norm,norm_neg]

theorem bandPair_zero (ψ : ℝ → ℝ) (w : SlabWave) : bandPair ψ 0 w^2=bandWeight ψ w := by
  simp only [bandPair,bandWeight,zero_sub,fourier_neg_re]; ring

theorem bandPair_cont {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous fun x : WaveCircle × SlabWave => bandPair ψ x.1 x.2 := by
  unfold bandPair
  have f1 : Continuous fun x : WaveCircle × SlabWave => (fourier 1 x.2.1).re :=
    Complex.continuous_re.comp ((map_continuous (fourier 1)).comp (continuous_fst.comp continuous_snd))
  have f2 : Continuous fun x : WaveCircle × SlabWave => (fourier 1 (x.1-x.2.1)).re :=
    Complex.continuous_re.comp ((map_continuous (fourier 1)).comp
      (continuous_fst.sub (continuous_fst.comp continuous_snd)))
  fun_prop

/-- Uniform closeness of the cutoffs to their `p=0` value. -/
theorem bandPair_unif {ψ : ℝ → ℝ} (hψ : Continuous ψ) {ε : ℝ} (ε0 : 0<ε) :
    ∃ η>0,∀ q : WaveCircle,dist q 0<η → ∀ w,|bandPair ψ q w-bandPair ψ 0 w|<ε := by
  have uc := CompactSpace.uniformContinuous_of_continuous (bandPair_cont hψ)
  obtain ⟨η,η0,hη⟩ := Metric.uniformContinuous_iff.1 uc ε ε0
  refine ⟨η,η0,fun q hq w => ?_⟩
  have := hη (a:=(q,w)) (b:=(0,w)) (by rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]; exact hq)
  rwa [Real.dist_eq] at this

/-- **The mass on a fibre of small momentum is controlled by the band and
the distance to the invariants.** -/
theorem band_fibre_mass (p : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x₀ : ℝ} (hx : x₀ ∈ Ioo (-2) 2)
    (hψ0 : ψ x₀ ≠ 0) : ∃ C : ℝ,0<C ∧ ∃ η>0,∃ h₀>0,
      ∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],2*π/N₁+2*π/N₂+2*π/N₃<h₀ →
        ∀ q : WaveCircle,dist q 0<η → ∀ (g : CellGrid N₁ N₂ N₃ → ℂ) (a b : ℂ),
          ∑ j,‖g j‖^2 ≤ C*(∑ j,‖(bandPair ψ q (cellPoint3 j):ℂ)*g j‖^2+
            ∑ j,‖g j-(a+b*(legFreq ν (cellPoint3 j))⁻¹)‖^2) := by
  obtain ⟨lam,lam0,h₀,h00,hband⟩ := band_grid_lower p hψ hx hψ0
  set r : SlabWave → ℝ := fun w => (legFreq ν w)⁻¹
  have rc : Continuous r := (legFreq_cont ν).inv₀ fun w => (legFreq_pos p w).ne'
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn rc.continuousOn
  have ψc : Continuous fun w : SlabWave => bandPair ψ 0 w :=
    (bandPair_cont hψ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨Ψ,hΨ⟩ := isCompact_univ.exists_bound_of_continuousOn ψc.continuousOn
  set R' := max 1 (R^2)
  set K := 4*R'/lam
  have K0 : 0<K := by positivity
  set ε := 1/Real.sqrt (12*K)
  have ε0 : 0<ε := by positivity
  have εK : 6*K*ε^2=1/2 := by
    simp only [ε]; rw [div_pow,Real.sq_sqrt (by positivity)]; field_simp; ring
  obtain ⟨η,η0,hη⟩ := bandPair_unif hψ ε0
  set Ψ' := max Ψ 0
  refine ⟨12*K+2*(6*K*Ψ'^2+2),by positivity,η,η0,h₀,h00,fun N₁ N₂ N₃ _ _ _ mesh q hq g a b => ?_⟩
  set G : ℝ := ((N₁*N₂*N₃:ℕ):ℝ)
  set h : CellGrid N₁ N₂ N₃ → ℂ := fun j => a+b*r (cellPoint3 j)
  set e : CellGrid N₁ N₂ N₃ → ℂ := fun j => g j-h j
  set s0 : CellGrid N₁ N₂ N₃ → ℝ := fun j => bandPair ψ 0 (cellPoint3 j)
  set m : CellGrid N₁ N₂ N₃ → ℝ := fun j => bandPair ψ q (cellPoint3 j)
  -- (1) the band sees `h`
  have b1 : lam*G*(‖a‖^2+‖b‖^2) ≤ ∑ j,‖(s0 j:ℂ)*h j‖^2 := by
    refine (hband N₁ N₂ N₃ mesh a b).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,bandPair_zero]
  -- (2) `h` is controlled by `|a|²+|b|²`
  have b2 : ∑ j,‖h j‖^2 ≤ 2*R'*G*(‖a‖^2+‖b‖^2) := by
    have pt (j : CellGrid N₁ N₂ N₃) : ‖h j‖^2 ≤ 2*R'*(‖a‖^2+‖b‖^2) := by
      have n1 : ‖h j‖ ≤ ‖a‖+‖b‖*|r (cellPoint3 j)| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have rr : |r (cellPoint3 j)|^2 ≤ R' := by
        have := hR (cellPoint3 j) (mem_univ _)
        rw [Real.norm_eq_abs] at this
        exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (le_max_right _ _)
      have R1 : 1 ≤ R' := le_max_left _ _
      have : (‖a‖+‖b‖*|r (cellPoint3 j)|)^2 ≤ 2*(‖a‖^2+‖b‖^2*|r (cellPoint3 j)|^2) := by
        nlinarith [sq_nonneg (‖a‖-‖b‖*|r (cellPoint3 j)|)]
      have : ‖h j‖^2 ≤ 2*(‖a‖^2+‖b‖^2*|r (cellPoint3 j)|^2) :=
        (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans this
      nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖]
    calc ∑ j,‖h j‖^2 ≤ ∑ _j : CellGrid N₁ N₂ N₃,2*R'*(‖a‖^2+‖b‖^2) := Finset.sum_le_sum fun j _ => pt j
      _ = 2*R'*G*(‖a‖^2+‖b‖^2) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        simp only [G,CellGrid,Fintype.card_prod,ZMod.card]; push_cast; ring
  have hh : ∑ j,‖h j‖^2 ≤ K*∑ j,‖(s0 j:ℂ)*h j‖^2 := by
    have : 2*R'*G*(‖a‖^2+‖b‖^2)=K/2*(lam*G*(‖a‖^2+‖b‖^2)) := by
      simp only [K]; field_simp; ring
    have := mul_le_mul_of_nonneg_left b1 (show 0 ≤ K/2 by positivity)
    have s : 0 ≤ ∑ j,‖(s0 j:ℂ)*h j‖^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    nlinarith
  -- (3) pointwise splitting of `s₀ h`
  have b3 (j : CellGrid N₁ N₂ N₃) : ‖(s0 j:ℂ)*h j‖^2 ≤
      3*(‖(m j:ℂ)*g j‖^2+ε^2*‖g j‖^2+Ψ'^2*‖e j‖^2) := by
    have dec : (s0 j:ℂ)*h j=(m j:ℂ)*g j+((s0 j-m j:ℝ):ℂ)*g j-(s0 j:ℂ)*e j := by
      simp only [e]; push_cast; ring
    have d1 : ‖((s0 j-m j:ℝ):ℂ)*g j‖ ≤ ε*‖g j‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hη q hq _).le (norm_nonneg _)
    have d2 : ‖(s0 j:ℂ)*e j‖ ≤ Ψ'*‖e j‖ := by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((hΨ _ (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _)
    have t : ‖(s0 j:ℂ)*h j‖ ≤ ‖(m j:ℂ)*g j‖+ε*‖g j‖+Ψ'*‖e j‖ := by
      rw [dec]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl d1)) d2)
    have := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith [sq_nonneg (‖(m j:ℂ)*g j‖-ε*‖g j‖),sq_nonneg (ε*‖g j‖-Ψ'*‖e j‖),
      sq_nonneg (‖(m j:ℂ)*g j‖-Ψ'*‖e j‖)]
  have b4 (j : CellGrid N₁ N₂ N₃) : ‖g j‖^2 ≤ 2*‖h j‖^2+2*‖e j‖^2 := by
    have : g j=h j+e j := by simp only [e]; ring
    rw [this]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (h j) (e j)) 2
    nlinarith [sq_nonneg (‖h j‖-‖e j‖)]
  set Sg := ∑ j,‖g j‖^2
  set Sm := ∑ j,‖(m j:ℂ)*g j‖^2
  set Se := ∑ j,‖e j‖^2
  set Sh := ∑ j,‖h j‖^2
  have c3 : ∑ j,‖(s0 j:ℂ)*h j‖^2 ≤ 3*(Sm+ε^2*Sg+Ψ'^2*Se) := by
    refine (Finset.sum_le_sum fun j _ => b3 j).trans_eq ?_
    rw [←Finset.mul_sum]; congr 1
    simp only [Sm,Sg,Se,Finset.mul_sum,Finset.sum_add_distrib]
  have c4 : Sg ≤ 2*Sh+2*Se := by
    refine (Finset.sum_le_sum fun j _ => b4 j).trans_eq ?_
    simp only [Sh,Se,Finset.mul_sum,Finset.sum_add_distrib]
  have Sm0 : 0 ≤ Sm := Finset.sum_nonneg fun j _ => sq_nonneg _
  have Se0 : 0 ≤ Se := Finset.sum_nonneg fun j _ => sq_nonneg _
  have : Sg ≤ 6*K*Sm+6*K*ε^2*Sg+(6*K*Ψ'^2+2)*Se := by nlinarith
  rw [εK] at this
  have p1 : 0 ≤ 12*K*Se := by positivity
  have p2 : 0 ≤ 2*(6*K*Ψ'^2+2)*Sm := by positivity
  nlinarith

/-- **The final contradiction of (stable).** Along a sequence of fine grids,
fibre families `f_p` of normalized mass at least `c>0` cannot have
vanishing mass at `|p|≥η` for every `η`, vanishing distance to
`span{1,Ω⁻¹}` and vanishing interior band. -/
theorem band_contradiction (p : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x₀ : ℝ} (hx : x₀ ∈ Ioo (-2) 2)
    (hψ0 : ψ x₀ ≠ 0) (N₁ N₂ N₃ : ℕ → ℕ) [∀ k,NeZero (N₁ k)] [∀ k,NeZero (N₂ k)] [∀ k,NeZero (N₃ k)]
    (mesh : Tendsto (fun k => 2*π/N₁ k+2*π/N₂ k+2*π/N₃ k) atTop (𝓝 0))
    (Z : ℕ → ℝ) (hZ : ∀ k,0<Z k)
    (f : ∀ k,ZMod (N₁ k) → CellGrid (N₁ k) (N₂ k) (N₃ k) → ℂ) (a b : ∀ k,ZMod (N₁ k) → ℂ)
    {c : ℝ} (c0 : 0<c) (mass : ∀ᶠ k in atTop,c ≤ (∑ q,∑ j,‖f k q j‖^2)/Z k)
    (outer : ∀ η>0,Tendsto (fun k => (∑ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => η ≤ dist (gridAngle q) 0),
      ∑ j,‖f k q j‖^2)/Z k) atTop (𝓝 0))
    (inv : Tendsto (fun k => (∑ q,∑ j,‖f k q j-(a k q+b k q*(legFreq ν (cellPoint3 j))⁻¹)‖^2)/Z k)
      atTop (𝓝 0))
    (band : Tendsto (fun k => (∑ q,∑ j,‖(bandPair ψ (gridAngle q) (cellPoint3 j):ℂ)*f k q j‖^2)/Z k)
      atTop (𝓝 0)) : False := by
  classical
  obtain ⟨C,C0,η,η0,h₀,h00,hC⟩ := band_fibre_mass p hψ hx hψ0
  have fine : ∀ᶠ k in atTop,2*π/N₁ k+2*π/N₂ k+2*π/N₃ k<h₀ := mesh.eventually (gt_mem_nhds h00)
  have lim : Tendsto (fun k => (∑ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => η ≤ dist (gridAngle q) 0),
      ∑ j,‖f k q j‖^2)/Z k+C*((∑ q,∑ j,‖(bandPair ψ (gridAngle q) (cellPoint3 j):ℂ)*f k q j‖^2)/Z k+
        (∑ q,∑ j,‖f k q j-(a k q+b k q*(legFreq ν (cellPoint3 j))⁻¹)‖^2)/Z k)) atTop (𝓝 0) := by
    simpa using (outer η η0).add ((band.add inv).const_mul C)
  have ev := lim.eventually (gt_mem_nhds c0)
  obtain ⟨k,hm,hf,he⟩ := (mass.and (fine.and ev)).exists
  -- split the mass into inner and outer fibres
  set S := fun q : ZMod (N₁ k) => ∑ j,‖f k q j‖^2
  set Mb := fun q : ZMod (N₁ k) => ∑ j,‖(bandPair ψ (gridAngle q) (cellPoint3 j):ℂ)*f k q j‖^2
  set Md := fun q : ZMod (N₁ k) => ∑ j,‖f k q j-(a k q+b k q*(legFreq ν (cellPoint3 j))⁻¹)‖^2
  have inner : ∀ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => ¬ η ≤ dist (gridAngle q) 0),
      S q ≤ C*(Mb q+Md q) := by
    intro q hq
    have := (Finset.mem_filter.1 hq).2
    exact hC (N₁ k) (N₂ k) (N₃ k) hf (gridAngle q) (lt_of_not_ge this) (f k q) (a k q) (b k q)
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : ZMod (N₁ k) => η ≤ dist (gridAngle q) 0) S
  have Mb0 : ∀ q,0 ≤ Mb q := fun q => Finset.sum_nonneg fun j _ => sq_nonneg _
  have Md0 : ∀ q,0 ≤ Md q := fun q => Finset.sum_nonneg fun j _ => sq_nonneg _
  have inS : ∑ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => ¬ η ≤ dist (gridAngle q) 0),S q ≤
      C*(∑ q,Mb q+∑ q,Md q) := by
    calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => ¬ η ≤ dist (gridAngle q) 0),C*(Mb q+Md q) :=
          Finset.sum_le_sum inner
      _ ≤ ∑ q,C*(Mb q+Md q) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun q _ _ => mul_nonneg C0.le (add_nonneg (Mb0 q) (Md0 q))
      _ = C*(∑ q,Mb q+∑ q,Md q) := by rw [←Finset.mul_sum,Finset.sum_add_distrib]
  have tot : ∑ q,S q ≤ ∑ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => η ≤ dist (gridAngle q) 0),S q+
      C*(∑ q,Mb q+∑ q,Md q) := by rw [←split]; linarith
  have Zk := hZ k
  have : (∑ q,S q)/Z k ≤ (∑ q ∈ Finset.univ.filter (fun q : ZMod (N₁ k) => η ≤ dist (gridAngle q) 0),S q)/Z k+
      C*((∑ q,Mb q)/Z k+(∑ q,Md q)/Z k) := by
    rw [←add_div,mul_div_assoc',←add_div]; exact div_le_div_of_nonneg_right tot Zk.le
  simp only [S,Mb,Md] at this hm he
  linarith

end
end SlabHeat3D
