import SlabHeat3D.StableParity
import SlabHeat3D.BandMass
import SlabHeat3D.FibreTransfer
import SlabHeat3D.FibreOuter
import SlabHeat3D.FibreSum

/-! # M3, the proof of (stable): the final contradiction

Paper (technical.tex): "In the periodic representation the surviving
components have opposite polarizations. Write `f_p(k)` for their
coefficients at total momentum `p`. By Lemma le:fibre their squared norms
sum to `1+o(1)` … Mass with `|p|≥η` vanishes for every `η>0`, the squared
distances to the cell representations of `span{1,Ω⁻¹}` sum to `o(1)` …
Apply these bounds to the equation for `u` to obtain `‖Eu‖=o(1)`. For
nonzero smooth `ψ` supported in `(-1,1)` the two interior cutoffs give the
multiplier `ψ(-2cos k₁)²` in the limit `p→0`, by Lemma le:inner-band. …
Thus all the mass vanishes, a contradiction."

The fibres are those of the Hartree coefficient `Y_*=𝓡ᵀŷ𝓡` of the unit
sector vector `ŷ`. Their mass is `2‖Y_*°‖²≥1`: `‖Y_*-ŷ‖=O(ε)` and the
equal polarizations are controlled by the vanishing two-leg loss
(`same_small`, `spin_null`). The return form tends to zero
(`return_exact`, `⟨ŷ,d⟩→0`), so Lemma le:return-positive (`return_mass`)
gives the outer mass and the distance to `span{1,Ω⁻¹}`, the latter read on
the grid by `null_grid` and attained by the best pair `a+bΩ⁻¹`
(`best_pair`). `‖Eŷ‖→0` gives the window input of Lemma le:inner-band
(`eNorm_chart`), hence the band. Transverse translation invariance leaves
only the fibres `p=(p₁,0)` (`fib_off`). `band_contradiction` closes the
argument.
-/

namespace SlabHeat3D.EulerSum
open Filter Topology Matrix Finset Real MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The best pair `a+bΩ⁻¹` -/

/-- **A best `L²` approximation by `a+b r`** exists (the orthogonal
projection onto `span{1,r}`). -/
theorem best_pair {ι : Type} [Fintype ι] (g r : ι → ℂ) :
    ∃ a b : ℂ,∀ a' b' : ℂ,∑ j,‖g j-(a+b*r j)‖^2 ≤ ∑ j,‖g j-(a'+b'*r j)‖^2 := by
  classical
  let toE : (ι → ℂ) → EuclideanSpace ℂ ι := fun f => WithLp.toLp 2 f
  set K : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ {toE (fun _ => 1),toE r}
  have hP : K.starProjection (toE g) ∈ K := Submodule.starProjection_apply_mem _ _
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.1 hP
  refine ⟨a,b,fun a' b' => ?_⟩
  have nrm (w : ι → ℂ) : ‖toE g-toE w‖^2=∑ j,‖g j-w j‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have mem : toE (fun j => a'+b'*r j) ∈ K :=
    Submodule.mem_span_pair.2 ⟨a',b',by ext j; simp [toE]⟩
  have le : ‖toE g-K.starProjection (toE g)‖ ≤ ‖toE g-toE (fun j => a'+b'*r j)‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩ (⟨_,mem⟩ : K)
  have e : K.starProjection (toE g)=toE (fun j => a+b*r j) := by
    rw [← hab]; ext j; simp [toE]
  rw [e] at le
  have := pow_le_pow_left₀ (norm_nonneg _) le 2
  rwa [nrm,nrm] at this

/-! ### Sums over the fibres `p=(p₁,0)` -/

section grid
variable {n M : ℕ} [NeZero M]

theorem sum_slab_le (F : SlabGrid n M → ℝ) (hF : ∀ p,0 ≤ F p) : ∑ q : ZMod (n+1),F (q,0) ≤ ∑ p,F p := by
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun q _ => single_le_sum (f:=fun x => F (q,x)) (fun x _ => hF (q,x)) (mem_univ 0)

theorem sum_slab_eq (F : SlabGrid n M → ℝ) (hF : ∀ p : SlabGrid n M,p.2 ≠ 0 → F p=0) :
    ∑ p,F p=∑ q : ZMod (n+1),F (q,0) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun q _ => sum_eq_single 0 (fun x _ hx => hF (q,x) hx) (by simp)

theorem gridG_pos : (0:ℝ)<(((n+1)*M*M:ℕ):ℝ) := by
  have : 0<M := NeZero.pos M
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) this) this

theorem cell_sum (g : SlabGrid n M → ℂ) :
    ∑ j,‖g j‖^2=(((n+1)*M*M:ℕ):ℝ)*‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) g‖^2 := by
  rw [cellLp_norm_sq,← mul_assoc,mul_inv_cancel₀ (gridG_pos (n:=n) (M:=M)).ne',one_mul]

/-- **The mass of the fibres `(p₁,0)`.** -/
theorem fib_mass {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (inv : ∀ (a : Face M) (x y : SlabCoord (Site n M)),Y (shiftC a x) (shiftC a y)=Y x y) :
    ∑ q : ZMod (n+1),∑ j,‖fib Y (q,0) j‖^2=(((n+1)*M*M:ℕ):ℝ)*(slabVolume n M/2*hsN (oppPart Y)^2) := by
  have e1 : ∑ p : SlabGrid n M,∑ j,‖fib Y p j‖^2=∑ q : ZMod (n+1),∑ j,‖fib Y (q,0) j‖^2 :=
    sum_slab_eq (fun p => ∑ j,‖fib Y p j‖^2) (fun p hp => by simp [fib_off inv hp])
  rw [← e1,← fib_energy,Finset.mul_sum]
  exact sum_congr rfl fun p _ => cell_sum _

theorem grid_angle_sub {N : ℕ} [NeZero N] (a b : ZMod N) : gridAngle (a-b)=gridAngle a-gridAngle b := by
  rw [sub_eq_add_neg,grid_angle_add,bare_grid_angle_neg,← sub_eq_add_neg]

/-- **The outer fibres `(p₁,0)`.** -/
theorem fib_outer (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (η : ℝ) :
    ∑ q ∈ univ.filter (fun q : ZMod (n+1) => η ≤ dist (gridAngle q) 0),∑ j,‖fib Y (q,0) j‖^2 ≤
      (((n+1)*M*M:ℕ):ℝ)*∑ p ∈ univ.filter (fun p : SlabGrid n M => η ≤ ‖wpt p‖),
        ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (fib Y p)‖^2 := by
  classical
  rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum]
  have e (q : ZMod (n+1)) : (if η ≤ dist (gridAngle q) 0 then ∑ j,‖fib Y (q,0) j‖^2 else 0)=
      (((n+1)*M*M:ℕ):ℝ)*(if η ≤ ‖wpt ((q,0) : SlabGrid n M)‖ then
        ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (fib Y (q,0))‖^2 else 0) := by
    rw [wpt_norm_fst _ rfl,← dist_zero_right]
    split_ifs <;> first | exact cell_sum _ | simp
  simp only [e]
  refine sum_slab_le (fun p => (((n+1)*M*M:ℕ):ℝ)*(if η ≤ ‖wpt p‖ then
    ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (fib Y p)‖^2 else 0)) fun p => ?_
  have := gridG_pos (n:=n) (M:=M)
  beta_reduce
  split_ifs <;> positivity

/-- **The interior band on the fibres `(p₁,0)`.** -/
theorem fib_band_q (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (ψ : ℝ → ℝ) :
    ∑ q : ZMod (n+1),∑ j,‖(bandPair ψ (gridAngle q) (cellPoint3 j):ℂ)*fib Y (q,0) j‖^2 ≤
      (((n+1)*M*M:ℕ):ℝ)*∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
          (fun k => (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*ψ (-2*(fourier 1 (gridAngle (p-k).1)).re)*
            fib Y p k)‖^2 := by
  rw [Finset.mul_sum]
  have e (q : ZMod (n+1)) : ∑ j,‖(bandPair ψ (gridAngle q) (cellPoint3 j):ℂ)*fib Y (q,0) j‖^2=
      (((n+1)*M*M:ℕ):ℝ)*‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
          (fun k => (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*
            ψ (-2*(fourier 1 (gridAngle (((q,0) : SlabGrid n M)-k).1)).re)*fib Y (q,0) k)‖^2 := by
    rw [← cell_sum (n:=n) (M:=M)]
    refine sum_congr rfl fun j _ => ?_
    simp only [bandPair,cellPoint3,Prod.fst_sub,grid_angle_sub]
    push_cast; ring_nf
  simp only [e]
  have := gridG_pos (n:=n) (M:=M)
  exact sum_slab_le (n:=n) (M:=M) (fun p => (((n+1)*M*M:ℕ):ℝ)*‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
    (fun k => (ψ (-2*(fourier 1 (gridAngle k.1)).re):ℂ)*ψ (-2*(fourier 1 (gridAngle (p-k).1)).re)*
      fib Y p k)‖^2) fun p => by positivity


theorem windowSq_nonneg (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) : 0 ≤ windowSq φ θ θs Z := by
  classical
  unfold windowSq
  exact sum_nonneg fun α _ => sum_nonneg fun β _ => by split_ifs <;> positivity

theorem eNorm_nonneg (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : 0 ≤ eNormSq φ θ θs Y := by
  unfold eNormSq
  have := windowSq_nonneg φ θ θs (oppPart Y).toBlocks₁₁
  have := windowSq_nonneg φ θ θs (oppPart Y).toBlocks₁₂
  have := windowSq_nonneg φ θ θs (oppPart Y).toBlocks₂₁
  have := windowSq_nonneg φ θ θs (oppPart Y).toBlocks₂₂
  exact mul_nonneg (by positivity) (by linarith)

end grid

/-! ### The contradiction -/

theorem tendsto_zero_of_le {x : ℕ → ℝ} (h0 : ∀ k,0 ≤ x k) (h : ∀ θ>0,∀ᶠ k in atTop,x k ≤ θ) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (h0 k),
    fun a ha => (h (a/2) (by positivity)).mono fun k hk => by linarith⟩

section contra
variable {m n : ℕ → ℕ} [∀ j,NeZero (m j)] {ε : ℕ → ℝ} (hε : ∀ k,0≤ε k) (hs : ∀ k,3*ε k<(1:ℝ)^4)

/-- **The final contradiction of (stable)** in exact coordinates: unit
sector vectors `ŷ` with `‖K_0ŷ‖→0`, `‖B_0ŷ‖→0`, `⟨ŷ,d⟩→0` and `‖Eŷ‖→0`
cannot exist. -/
theorem stable_contra (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) {A : ℝ} (hA : 0 ≤ A)
    (hnM : ∀ k,(n k:ℝ) ≤ A*m (n k)) (hε0 : Tendsto ε atTop (𝓝 0))
    (y : ∀ k,QSpace (n k) (m (n k))) (hy : ∀ k,‖y k‖=1) (hys : ∀ k,y k ∈ secSub (n:=n k) (M:=m (n k)))
    (hK : Tendsto (fun k => ‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖) atTop (𝓝 0))
    (hB : Tendsto (fun k => ‖bStab (n:=n k) (M:=m (n k)) (y k)‖) atTop (𝓝 0))
    (h0 : Tendsto (fun k => ⟪y k,dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k)⟫_ℝ) atTop (𝓝 0))
    {θs : ℝ} (hθπ : θs ≤ π/2) (hθs : 3/4 ≤ Real.cos θs)
    (φ : ∀ k,Face (m (n k)) → Fin (n k+1) → Fin (n k+1) → ℝ) (θ : ∀ k,Face (m (n k)) → Fin (n k+1) → ℝ)
    (orth : ∀ k a j l,∑ i,φ k a j i*φ k a l i=if j=l then 1 else 0) (hθ : ∀ k a j,θ k a j ∈ Set.Icc 0 π)
    (eig : ∀ k a j,Bonded.realBlock (exactStiffness (n k) (m (n k)) 1 1 (ε k)) a *ᵥ φ k a j=
      Bonded.hMode (m (n k)) (ε k) a (-2*Real.cos (θ k a j)) • φ k a j)
    (hφ : ∀ k a,φ k (-a)=φ k a) (hθn : ∀ k a,θ k (-a)=θ k a)
    (par : ∀ k a j,∃ σ : ℝ,σ^2=1 ∧ ∀ i,φ k a j (Fin.rev i)=σ*φ k a j i)
    (hE : Tendsto (fun k => ‖eMap (φ k) (θ k) θs (y k)‖) atTop (𝓝 0)) : False := by
  classical
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  have D0 : 0 ≤ hexD := hexD_nonneg
  set b := 1+2*stiffW 1 1 with hb_def
  have b0 : 0<b := by positivity
  set L := 2*(1+2*stiffW 1 1) with hL
  obtain ⟨C,hC⟩ : ∃ C : ∀ k,Matrix (SlabCoord (Site (n k) (m (n k)))) (SlabCoord (Site (n k) (m (n k)))) ℝ,
      ∀ k,C k=toHartree (hε k) (hs k) (toMat (y k)) := ⟨_,fun k => rfl⟩
  obtain ⟨U,hU⟩ : ∃ U : ∀ k,Matrix (Site (n k) (m (n k))) (Site (n k) (m (n k))) ℝ,
      ∀ k,U k=hartreeEnergyRoot (n k) (m (n k)) one_pos zero_le_one (hε k) (hs k) := ⟨_,fun k => rfl⟩
  have symC (k : ℕ) : (C k)ᵀ=C k := by rw [hC k]; exact hartree_coeff_symm (hε k) (hs k) (hys k)
  have shC (k : ℕ) : ∀ (a : Face (m (n k))) (x z : SlabCoord (Site (n k) (m (n k)))),
      C k (shiftC a x) (shiftC a z)=C k x z := fun a x z => by
    rw [hC k]; exact hartree_coeff_shift (hε k) (hs k) (hys k) a x z
  have hY1 (k : ℕ) : hsN (toMat (y k))=1 := by
    have e := eu_norm_mat (y k)
    rw [hy k,one_pow] at e
    nlinarith [hsN_nonneg (toMat (y k))]
  -- `ε` is small
  have hsm : ∀ᶠ k in atTop,ε k*n3W 1 1 ≤ 1/2 := by
    filter_upwards [hε0.eventually (Iic_mem_nhds (by positivity : (0:ℝ)<1/(2*n3W 1 1+1)))] with k h
    calc ε k*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right h n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- the chart
  have chart : ∀ᶠ k in atTop,hsN (C k) ≤ b ∧
      hsN (twoLeg (U k) (C k)) ≤ L*(‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖+
        2*‖bStab (n:=n k) (M:=m (n k)) (y k)‖)+2*(L*(ε k*hexD)) ∧
      hsN (C k-toMat (y k)) ≤ ε k*hexD*(1+L) := by
    filter_upwards [hsm] with k hsm
    have hA2 := chartA_norm (n:=n k) (M:=m (n k)) (hε k) (hs k) hsm
    have hA1 := chartA_sub_one (n:=n k) (M:=m (n k)) (hε k) (hs k) hsm
    set a := ‖chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)‖ with ha
    have a0 : 0 ≤ a := norm_nonneg _
    have c1 : (1+a)^2 ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
    have c2 : 1+a ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
    refine ⟨?_,?_,?_⟩
    · rw [hC k]
      refine (hartree_coeff_norm (hε k) (hs k) (y k)).trans ?_
      rw [hy k,mul_one,← ha]; linarith
    · rw [hC k,hU k]
      refine (twoLeg_hartree (hε k) (hs k) hsm (y k)).trans ?_
      have f := faceMap_le (hys k).1
      rw [hy k,mul_one,← ha]
      have hd : 0 ≤ ε k*hexD := mul_nonneg (hε k) D0
      have k0 : 0 ≤ ‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖ := norm_nonneg _
      have f0 : 0 ≤ ‖faceMap (y k)‖ := norm_nonneg _
      exact add_le_add (mul_le_mul c1 (by linarith) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 hd) zero_le_two)
    · have q := chart_sub_le (chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)) (toMat (y k))
      rw [hY1 k,mul_one,← ha] at q
      have hd : 0 ≤ ε k*hexD := mul_nonneg (hε k) D0
      rw [hC k,toHartree_eq]
      calc _ ≤ ‖chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)-1‖*(2+a) := q
        _ ≤ ε k*hexD*(1+L) := mul_le_mul hA1 (by linarith) (by positivity) hd
  have hT : Tendsto (fun k => L*(‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖+
      2*‖bStab (n:=n k) (M:=m (n k)) (y k)‖)+2*(L*(ε k*hexD))) atTop (𝓝 0) := by
    have := ((hK.add (hB.const_mul 2)).const_mul L).add (((hε0.mul_const hexD).const_mul L).const_mul 2)
    simpa using this
  have hTL : Tendsto (fun k => hsN (twoLeg (U k) (C k))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun k => hsN_nonneg _) (chart.mono fun k h => h.2.1) hT
  have hCY : Tendsto (fun k => hsN (C k-toMat (y k))) atTop (𝓝 0) := by
    have t : Tendsto (fun k => ε k*hexD*(1+L)) atTop (𝓝 0) := by
      simpa using (hε0.mul_const hexD).mul_const (1+L)
    exact squeeze_zero' (Eventually.of_forall fun k => hsN_nonneg _) (chart.mono fun k h => h.2.2) t
  -- the return form tends to zero
  obtain ⟨ε1,ε10,Q,Q0,hQ⟩ := return_exact hA
  have hbf : ∀ κ>0,∀ᶠ k in atTop,(∫ t in (0:ℝ)..(n k),boardForm (U k) t (C k) (C k)) ≤ κ := by
    intro κ κ0
    have hεQ : Tendsto (fun k => ε k*Q) atTop (𝓝 0) := by simpa using hε0.mul_const Q
    filter_upwards [hε0.eventually (Iic_mem_nhds ε10),h0.eventually (Iio_mem_nhds (by positivity : (0:ℝ)<κ/4)),
      hεQ.eventually (Iio_mem_nhds (by positivity : (0:ℝ)<κ/2))] with k h1 h2 h3
    have q := hQ (n k) (m (n k)) (hnM k) (hε k) (hs k) h1 (y k) (hys k)
    rw [hy k,one_pow,mul_one,← hC k,← hU k] at q
    have := (abs_le.mp q).1
    linarith
  -- the equal polarizations vanish
  have hsame : ∀ δ>0,∀ᶠ k in atTop,hsN (samePart (C k)) ≤ δ := by
    intro δ δ0
    obtain ⟨τ,τ0,e,e0,n₀,sp⟩ := spin_null (ν:=1) one_pos b0 (δ:=2*δ) (by positivity)
    filter_upwards [chart,hn.eventually (eventually_ge_atTop n₀),hε0.eventually (Iic_mem_nhds e0),
      hTL.eventually (Iic_mem_nhds τ0)] with k h1 h2 h3 h4
    rw [hU k] at h4
    have q := sp (n k) (m (n k)) (hε k) (hs k) (C k) h2 h3 h1.1 h4
    have r := same_small (ν:=1) one_pos (C k)
    linarith
  -- the mass
  have hmass : ∀ᶠ k in atTop,1 ≤ 2*hsN (oppPart (C k))^2 := by
    filter_upwards [hsame (1/10) (by norm_num),hCY.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1/10))]
      with k h1 h2
    have t := hsN_sub (C k) (C k-toMat (y k))
    rw [sub_sub_cancel,hY1 k] at t
    have p := polar_pythagoras (C k)
    have s0 := hsN_nonneg (samePart (C k))
    nlinarith [hsN_nonneg (C k)]
  -- the window input of le:inner-band
  have hEn : Tendsto (fun k => eNormSq (φ k) (θ k) θs (C k)) atTop (𝓝 0) := by
    have t : Tendsto (fun k => 2*‖eMap (φ k) (θ k) θs (y k)‖^2+2*(ε k*hexD*(1+L))^2) atTop (𝓝 0) := by
      have := ((hE.pow 2).const_mul 2).add ((((hε0.mul_const hexD).mul_const (1+L)).pow 2).const_mul 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun k => eNorm_nonneg _ _ _ _) ?_ t
    filter_upwards [hsm] with k hsm
    have q := eNorm_chart (orth k) (hφ k) (hθn k) θs (par k)
      (chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)) (hys k)
    have hA1 := chartA_sub_one (n:=n k) (M:=m (n k)) (hε k) (hs k) hsm
    have hA2 := chartA_norm (n:=n k) (M:=m (n k)) (hε k) (hs k) hsm
    set a := ‖chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)‖ with ha
    have a0 : 0 ≤ a := norm_nonneg _
    have c2 : 1+a ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
    have ew : hsN (winE (φ k) (θ k) θs (toMat (y k)))=‖eMap (φ k) (θ k) θs (y k)‖ := by
      have e := eu_norm_mat (eMap (φ k) (θ k) θs (y k))
      have : toMat (eMap (φ k) (θ k) θs (y k))=winE (φ k) (θ k) θs (toMat (y k)) := rfl
      rw [this] at e
      have h1 := hsN_nonneg (winE (φ k) (θ k) θs (toMat (y k)))
      have h2 := norm_nonneg (eMap (φ k) (θ k) θs (y k))
      nlinarith [sq_nonneg (hsN (winE (φ k) (θ k) θs (toMat (y k)))-‖eMap (φ k) (θ k) θs (y k)‖)]
    rw [ew,hY1 k,mul_one] at q
    have hd : 0 ≤ ε k*hexD := mul_nonneg (hε k) D0
    have u : ‖chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)-1‖*(2+a) ≤ ε k*hexD*(1+L) :=
      mul_le_mul hA1 (by linarith) (by linarith) hd
    have u2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by linarith)) u 2
    rw [hC k,toHartree_eq]
    linarith
  -- the cutoff
  obtain ⟨ψ,hψc,hψ1,hψ0⟩ : ∃ ψ : ℝ → ℝ,Continuous ψ ∧ (∀ x,1 ≤ |x| → ψ x=0) ∧ ψ 0 ≠ 0 :=
    ⟨fun x => max 0 (1/2-|x|),continuous_const.max (continuous_const.sub continuous_abs),
      fun x hx => max_eq_left (by linarith),by norm_num⟩
  -- the grids
  have G0 (k : ℕ) := gridG_pos (n:=n k) (M:=m (n k))
  have V0 (k : ℕ) := slab_volume_pos (n:=n k) (M:=m (n k))
  set Z : ℕ → ℝ := fun k => (((n k+1)*m (n k)*m (n k):ℕ):ℝ)*slabVolume (n k) (m (n k))/4 with hZd
  have hZ (k : ℕ) : 0<Z k := by have := G0 k; have := V0 k; simp only [Z]; positivity
  have ratio (k : ℕ) {X P : ℝ} (h : X ≤ (((n k+1)*m (n k)*m (n k):ℕ):ℝ)*P) :
      X/Z k ≤ 4*(slabVolume (n k) (m (n k)))⁻¹*P := by
    have := G0 k; have := V0 k
    rw [div_le_iff₀ (hZ k)]
    refine h.trans (le_of_eq ?_)
    simp only [Z]; field_simp
  have mesh : Tendsto (fun k => 2*π/((n k+1:ℕ):ℝ)+2*π/(m (n k):ℝ)+2*π/(m (n k):ℝ)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun k => ((n k+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hn)
    have t2 : Tendsto (fun k => (m (n k):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (hm.comp hn)
    have := ((tendsto_const_nhds (x:=2*π)).div_atTop t1).add
      (((tendsto_const_nhds (x:=2*π)).div_atTop t2).add ((tendsto_const_nhds (x:=2*π)).div_atTop t2))
    simpa [add_assoc] using this
  set f : ∀ k,ZMod (n k+1) → CellGrid (n k+1) (m (n k)) (m (n k)) → ℂ := fun k q j => fib (C k) (q,0) j
    with hf
  choose a b' hab using fun k (q : ZMod (n k+1)) =>
    best_pair (f k q) (fun j => (((legFreq 1 (cellPoint3 j))⁻¹ : ℝ) : ℂ))
  -- the mass
  have mass : ∀ᶠ k in atTop,1 ≤ (∑ q,∑ j,‖f k q j‖^2)/Z k := by
    filter_upwards [hmass] with k h
    have e := fib_mass (shC k)
    simp only [f]
    rw [e,le_div_iff₀ (hZ k),one_mul]
    have := G0 k; have := V0 k
    simp only [Z]
    nlinarith [mul_nonneg (mul_pos (G0 k) (V0 k)).le (sub_nonneg.2 h)]
  -- the outer mass
  have outer : ∀ η>0,Tendsto (fun k => (∑ q ∈ Finset.univ.filter (fun q : ZMod (n k+1) => η ≤ dist (gridAngle q) 0),
      ∑ j,‖f k q j‖^2)/Z k) atTop (𝓝 0) := by
    intro η hη
    refine tendsto_zero_of_le (fun k => div_nonneg (sum_nonneg fun q _ => sum_nonneg fun j _ => sq_nonneg _)
      (hZ k).le) fun θ' hθ' => ?_
    obtain ⟨κ,κ0,e,e0,τ,τ0,ev⟩ := return_mass (m:=m) one_pos hm hA b0 (η':=η) (θ:=θ') hη hθ'
    filter_upwards [hn.eventually ev,chart,hε0.eventually (Iic_mem_nhds e0),hTL.eventually (Iic_mem_nhds τ0),
      hbf κ κ0] with k h1 h2 h3 h4 h5
    rw [hU k] at h4 h5
    have r := (h1 (hnM k) (hε k) (hs k) (C k) h3 h2.1 h4 (symC k) (shC k) h5).1
    exact (ratio k (fib_outer (C k) η)).trans r
  -- the distance to `span{1,Ω⁻¹}`
  have inv : Tendsto (fun k => (∑ q,∑ j,‖f k q j-(a k q+b' k q*(legFreq 1 (cellPoint3 j))⁻¹)‖^2)/Z k)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_le (fun k => div_nonneg (sum_nonneg fun q _ => sum_nonneg fun j _ => sq_nonneg _)
      (hZ k).le) fun θ' hθ' => ?_
    set ε' := θ'/(4*b^2) with hε'
    have ε'0 : 0<ε' := by positivity
    obtain ⟨κ,κ0,e,e0,τ,τ0,ev⟩ := return_mass (m:=m) one_pos hm hA b0 (η':=1) (θ:=θ'/4) one_pos (by positivity)
    obtain ⟨h₀,h00,hng⟩ := null_grid (ν:=1) one_pos ε'0
    filter_upwards [hn.eventually ev,chart,hε0.eventually (Iic_mem_nhds e0),hTL.eventually (Iic_mem_nhds τ0),
      hbf κ κ0,mesh.eventually (Iio_mem_nhds h00)] with k h1 h2 h3 h4 h5 h6
    rw [hU k] at h4 h5
    have r := (h1 (hnM k) (hε k) (hs k) (C k) h3 h2.1 h4 (symC k) (shC k) h5).2
    choose a₁ b₁ hq using fun q => hng (n k+1) (m (n k)) (m (n k)) h6 (f k q)
    obtain ⟨G,hG⟩ : ∃ G : ℝ,G=(((n k+1)*m (n k)*m (n k):ℕ):ℝ) := ⟨_,rfl⟩
    obtain ⟨Dq,hDq⟩ : ∃ Dq : ZMod (n k+1) → ℝ,∀ q,Dq q=‖cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (f k q)-
        (collisionNull 1 one_pos).starProjection (cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (f k q))‖^2 :=
      ⟨_,fun q => rfl⟩
    obtain ⟨Nq,hNq⟩ : ∃ Nq : ZMod (n k+1) → ℝ,∀ q,Nq q=‖cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (f k q)‖^2 :=
      ⟨_,fun q => rfl⟩
    have G0' : 0<G := hG ▸ G0 k
    have step (q : ZMod (n k+1)) : ∑ j,‖f k q j-(a k q+b' k q*(legFreq 1 (cellPoint3 j))⁻¹)‖^2 ≤
        G*(2*Dq q+ε'*Nq q) := by
      refine (hab k q (a₁ q) (b₁ q)).trans ?_
      have := hq q
      rw [← hG,inv_mul_le_iff₀ G0',← hDq,← hNq] at this
      simpa only [Complex.ofReal_inv] using this
    have sD : ∑ q,Dq q ≤ ∑ p,‖cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (fib (C k) p)-
        (collisionNull 1 one_pos).starProjection (cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (fib (C k) p))‖^2 :=
      (sum_congr rfl fun q _ => hDq q).trans_le
        (sum_slab_le (fun p => ‖cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (fib (C k) p)-
        (collisionNull 1 one_pos).starProjection (cellLp (N₁:=n k+1) (N₂:=m (n k)) (N₃:=m (n k)) (fib (C k) p))‖^2)
        fun p => sq_nonneg _)
    have sN : ∑ q,Nq q ≤ slabVolume (n k) (m (n k))/2*b^2 := by
      have e := fib_mass (shC k)
      rw [← hG] at e
      have c (q : ZMod (n k+1)) : Nq q=G⁻¹*∑ j,‖f k q j‖^2 := by
        rw [hNq q,cell_sum (n:=n k) (M:=m (n k)),← hG,← mul_assoc,inv_mul_cancel₀ G0'.ne',one_mul]
      rw [sum_congr rfl fun q _ => c q,← Finset.mul_sum]
      have e' : ∑ q,∑ j,‖f k q j‖^2=G*(slabVolume (n k) (m (n k))/2*hsN (oppPart (C k))^2) := e
      rw [e',← mul_assoc,inv_mul_cancel₀ G0'.ne',one_mul]
      have o := pow_le_pow_left₀ (hsN_nonneg _) ((opp_le (C k)).trans h2.1) 2
      exact mul_le_mul_of_nonneg_left o (by have := V0 k; positivity)
    have tot : ∑ q,∑ j,‖f k q j-(a k q+b' k q*(legFreq 1 (cellPoint3 j))⁻¹)‖^2 ≤
        G*(2*∑ q,Dq q+ε'*∑ q,Nq q) := by
      refine (sum_le_sum fun q _ => step q).trans (le_of_eq ?_)
      simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    refine (ratio k (hG ▸ tot)).trans ?_
    have := V0 k
    have e1 : 4*(slabVolume (n k) (m (n k)))⁻¹*(slabVolume (n k) (m (n k))/2*b^2)=2*b^2 := by
      field_simp; ring
    have q1 : 4*(slabVolume (n k) (m (n k)))⁻¹*∑ q,Dq q ≤ θ'/4 :=
      (mul_le_mul_of_nonneg_left sD (by positivity)).trans r
    have q2 : 4*(slabVolume (n k) (m (n k)))⁻¹*∑ q,Nq q ≤ 2*b^2 :=
      (mul_le_mul_of_nonneg_left sN (by positivity)).trans e1.le
    have q3 : ε'*(2*b^2)=θ'/2 := by simp only [ε']; field_simp; ring
    calc 4*(slabVolume (n k) (m (n k)))⁻¹*(2*∑ q,Dq q+ε'*∑ q,Nq q)=
          2*(4*(slabVolume (n k) (m (n k)))⁻¹*∑ q,Dq q)+ε'*(4*(slabVolume (n k) (m (n k)))⁻¹*∑ q,Nq q) := by ring
      _ ≤ 2*(θ'/4)+ε'*(2*b^2) := add_le_add (by linarith) (mul_le_mul_of_nonneg_left q2 ε'0.le)
      _ = θ' := by rw [q3]; ring
  -- the interior band
  have band : Tendsto (fun k => (∑ q,∑ j,‖(bandPair ψ (gridAngle q) (cellPoint3 j):ℂ)*f k q j‖^2)/Z k)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_le (fun k => div_nonneg (sum_nonneg fun q _ => sum_nonneg fun j _ => sq_nonneg _)
      (hZ k).le) fun θ' hθ' => ?_
    obtain ⟨τ,τ0,e,e0,n₀,hib⟩ := inner_band hψc hψ1 hθπ hθs b0 hθ'
    filter_upwards [hn.eventually (eventually_ge_atTop n₀),chart,hε0.eventually (Iic_mem_nhds e0),
      hTL.eventually (Iic_mem_nhds τ0),hEn.eventually (Iic_mem_nhds τ0)] with k h1 h2 h3 h4 h5
    rw [hU k] at h4
    have r := hib (n k) (m (n k)) (hε k) (hs k) (C k) (φ k) (θ k) (orth k) (hθ k) (eig k) h1 h3 h2.1 h4 h5
    exact (ratio k (fib_band_q (C k) ψ)).trans r
  exact band_contradiction (ν:=1) one_pos hψc (x₀:=0) (by norm_num) hψ0 (fun k => n k+1) (fun k => m (n k))
    (fun k => m (n k)) mesh Z hZ f a b' one_pos mass outer inv band

end contra

end
end SlabHeat3D.EulerSum
