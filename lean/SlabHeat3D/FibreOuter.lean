import SlabHeat3D.FibreNear
import SlabHeat3D.FibreMismatch
import SlabHeat3D.FibreCount
import SlabHeat3D.BandGrid

/-! # M3, Lemma le:return-positive: fibres of large total momentum

Paper (proof of Lemma le:return-positive): "For `|p|≥η` one has
`|Ω(k)-Ω(p-k)|≥c|sin(p₁/2)sin(k₁-p₁/2)|`, so the relative number of grid
points with mismatch at most `d` is `C_η d+C/N`; Cauchy--Schwarz with the
bounded kernel gains the square root of this fraction, and the rest has
vanishing norm by Lemma le:fibre for fixed `d`. In the same region the real
part of the multiplication may use one frequency for both legs, and approaches
`λ(k)+λ(p-k)≥2λ_*`."

Total momentum `p=(p₁,0,0)` (the sector is invariant under transverse
translations). On the grid, `Ω` is `√(latticeEnergy ν² ·)` at the real angles
`2πq/N`, so `frequency_mismatch` and `small_sin_count` bound the number of
grid points with mismatch at most `d` by `(3Nδ+5)M²`, `δ=d/(c|sin(p₁/2)|)`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {ν : ℝ}

/-! ## Counting grid points of small mismatch -/

/-- The real angle `2πq/N` of a grid momentum. -/
def gAng {N : ℕ} (q : ZMod N) : ℝ := 2*π*(q.val:ℝ)/(N:ℝ)

theorem gridAngle_gAng {N : ℕ} [NeZero N] (q : ZMod N) : gridAngle q=((gAng q:ℝ):WaveCircle) := by
  unfold gridAngle unitAngle gAng; rw [mul_div_assoc]

theorem cos_gridAngle {N : ℕ} [NeZero N] (q : ZMod N) : (fourier 1 (gridAngle q)).re=Real.cos (gAng q) := by
  rw [gridAngle_gAng,fourier_coe_re]

section count
variable {n M : ℕ} [NeZero M]

theorem gridFreq_lattice (k : SlabGrid n M) :
    EulerSum.gridFreq ν k=Real.sqrt (latticeEnergy (ν^2) (gAng k.1,gAng k.2.1,gAng k.2.2)) := by
  unfold EulerSum.gridFreq bareFrequency limitingNormalMass latticeEnergy
  simp only [gridPoint,cos_gridAngle]
  congr 1; ring

theorem gridFreq_sub_lattice (p : SlabGrid n M) (hp : p.2=0) (k : SlabGrid n M) :
    EulerSum.gridFreq ν (p-k)=
      Real.sqrt (latticeEnergy (ν^2) (gAng p.1-gAng k.1,-gAng k.2.1,-gAng k.2.2)) := by
  unfold EulerSum.gridFreq bareFrequency limitingNormalMass latticeEnergy
  have e1 : gridAngle (p-k).1=((gAng p.1-gAng k.1:ℝ):WaveCircle) := by
    rw [Prod.fst_sub,sub_eq_add_neg,EulerSum.grid_angle_add,bare_grid_angle_neg,gridAngle_gAng,gridAngle_gAng,
      ← AddCircle.coe_neg,← AddCircle.coe_add,← sub_eq_add_neg]
  have e2 : gridAngle (p-k).2.1=((-gAng k.2.1:ℝ):WaveCircle) := by
    rw [Prod.snd_sub,hp,zero_sub,Prod.fst_neg,bare_grid_angle_neg,gridAngle_gAng,AddCircle.coe_neg]
  have e3 : gridAngle (p-k).2.2=((-gAng k.2.2:ℝ):WaveCircle) := by
    rw [Prod.snd_sub,hp,zero_sub,Prod.snd_neg,bare_grid_angle_neg,gridAngle_gAng,AddCircle.coe_neg]
  simp only [gridPoint,e1,e2,e3,fourier_coe_re]
  congr 1; ring

/-- The constant of `frequency_mismatch`. -/
def mmc (ν : ℝ) : ℝ := 4/(2*Real.sqrt (ν^2+12))

theorem mmc_pos : 0<mmc ν := by unfold mmc; positivity

/-- **The number of grid points with mismatch at most `d`.** -/
theorem mismatch_count (hν : 0<ν) (p : SlabGrid n M) (hp : p.2=0) {s d : ℝ} (hs : 0<s)
    (hsin : s ≤ |Real.sin (gAng p.1/2)|) (hd : 0 ≤ d) :
    (((univ : Finset (SlabGrid n M)).filter fun k =>
        |EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)| ≤ d).card:ℝ) ≤
      (3*((n+1:ℕ):ℝ)*(d/(mmc ν*s))+5)*(M:ℝ)^2 := by
  set δ := d/(mmc ν*s)
  have c0 := mmc_pos (ν:=ν)
  have δ0 : 0 ≤ δ := by positivity
  set B := (univ : Finset (ZMod (n+1))).filter fun q => |Real.sin (gAng q-gAng p.1/2)| ≤ δ
  have hB : (B.card:ℝ) ≤ 3*((n+1:ℕ):ℝ)*δ+5 := by
    have A := small_sin_count (n+1) (Nat.succ_pos n) (gAng p.1/2) δ δ0
    refine le_trans ?_ A
    exact_mod_cast Finset.card_le_card_of_injOn (fun q : ZMod (n+1) => q.val)
      (fun q hq => by
        simp only [B,Finset.coe_filter,Set.mem_setOf_eq,Finset.mem_univ,true_and] at hq
        simp only [Finset.coe_filter,Finset.mem_range,Set.mem_setOf_eq]
        exact ⟨ZMod.val_lt q,hq⟩)
      (fun a _ b _ h => ZMod.val_injective _ h)
  have sub : ((univ : Finset (SlabGrid n M)).filter fun k =>
      |EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)| ≤ d) ⊆ B ×ˢ (univ : Finset (Face M)) := by
    intro k hk
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk
    simp only [Finset.mem_product,Finset.mem_univ,and_true,B,Finset.mem_filter,true_and]
    have m := frequency_mismatch (m:=ν^2) (by positivity) (gAng p.1) (gAng k.1) (gAng k.2.1) (gAng k.2.2)
    rw [← gridFreq_lattice,← gridFreq_sub_lattice p hp] at m
    have m' : mmc ν*(|Real.sin (gAng p.1/2)| * |Real.sin (gAng k.1-gAng p.1/2)|) ≤ d := by
      rw [← abs_mul]; exact m.trans hk
    have : mmc ν*(s * |Real.sin (gAng k.1-gAng p.1/2)|) ≤ d :=
      le_trans (by gcongr) m'
    rw [show δ=d/(mmc ν*s) from rfl,le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ ((B ×ˢ (univ : Finset (Face M))).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
    _ = (B.card:ℝ)*(M:ℝ)^2 := by
        rw [Finset.card_product,Finset.card_univ,card_face]; push_cast; ring
    _ ≤ _ := by gcongr

end count

/-! ## Fibres of large total momentum have `|sin(p₁/2)|` bounded below -/

section angle
variable {n M : ℕ} [NeZero M]

omit [NeZero M] in
theorem wpt_norm_fst (p : SlabGrid n M) (hp : p.2=0) : ‖EulerSum.wpt p‖=‖gridAngle p.1‖ := by
  have z : gridAngle (0 : ZMod M)=0 := by simp [gridAngle,unitAngle]
  simp only [EulerSum.wpt,gridPoint,hp,Prod.fst_zero,Prod.snd_zero,z,Prod.norm_def,norm_zero]
  simp

theorem sin_half_sq (x : ℝ) : Real.sin (x/2)^2=1/2-Real.cos x/2 := by
  have a := Real.cos_sq (x/2); have b := Real.sin_sq_add_cos_sq (x/2)
  rw [show 2*(x/2)=x by ring] at a; linarith

omit [NeZero M] in
/-- On fibres with `|p|≥η` the factor `|sin(p₁/2)|` of the mismatch is at least `sin(min η π/2)`. -/
theorem outer_sin (p : SlabGrid n M) (hp : p.2=0) {η : ℝ} (hη : 0<η) (h : η ≤ ‖EulerSum.wpt p‖) :
    Real.sin (min η π/2) ≤ |Real.sin (gAng p.1/2)| := by
  rw [wpt_norm_fst p hp] at h
  have hθ : ‖gridAngle p.1‖ ≤ π := by
    have := AddCircle.norm_le_half_period (p:=2*π) (x:=gridAngle p.1) (by positivity)
    rwa [abs_of_pos (by positivity),mul_div_cancel_left₀ _ two_ne_zero] at this
  have c : Real.cos (gAng p.1)=Real.cos ‖gridAngle p.1‖ := by rw [← cos_gridAngle,circle_cos_norm]
  have m0 : 0<min η π := lt_min hη Real.pi_pos
  have s0 : 0 ≤ Real.sin (min η π/2) :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [min_le_right η π,Real.pi_pos])).le
  have key : Real.sin (min η π/2)^2 ≤ |Real.sin (gAng p.1/2)|^2 := by
    rw [sq_abs,sin_half_sq,sin_half_sq,c]
    have := Real.cos_le_cos_of_nonneg_of_le_pi m0.le hθ ((min_le_left _ _).trans h)
    linarith
  exact (pow_le_pow_iff_left₀ s0 (abs_nonneg _) two_ne_zero).1 key

theorem outer_sin_pos {η : ℝ} (hη : 0<η) : 0<Real.sin (min η π/2) :=
  Real.sin_pos_of_pos_of_lt_pi (by have := lt_min hη Real.pi_pos; positivity)
    (by linarith [min_le_right η π,Real.pi_pos])

end angle

/-! ## Grid inequalities -/

section grid
variable {n M : ℕ} [NeZero M]
local notation "cL" => cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
local notation "G" => (((n+1)*M*M:ℕ):ℝ)

/-- **The `ℓ¹` average splits** into the points of mismatch at most `d`, where Cauchy--Schwarz gains
the square root of their fraction, and the rest, controlled by the mismatch. -/
theorem l1_split (Δ : SlabGrid n M → ℝ) {d : ℝ} (hd : 0<d) (f : SlabGrid n M → ℂ) :
    G⁻¹*∑ k,‖f k‖ ≤
      Real.sqrt (G⁻¹*((univ.filter fun k => |Δ k| ≤ d).card:ℝ))*‖cL f‖+
        d⁻¹*‖cL (fun k => (Δ k:ℂ)*f k)‖ := by
  have G0 : (0:ℝ)<G := G_pos (N₁:=n+1) (N₂:=M) (N₃:=M)
  set b : SlabGrid n M → ℝ := fun k => if |Δ k| ≤ d then 1 else 0
  have pt (k : SlabGrid n M) : ‖f k‖ ≤ ‖f k‖*b k+d⁻¹*‖(Δ k:ℂ)*f k‖ := by
    simp only [b]
    split_ifs with h
    · have : 0 ≤ d⁻¹*‖(Δ k:ℂ)*f k‖ := by positivity
      linarith
    · replace h := (not_le.1 h)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have : ‖f k‖ ≤ d⁻¹*(|Δ k| * ‖f k‖) := by
        rw [← mul_assoc,inv_mul_eq_div]
        exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hd).2 h.le)
      linarith
  have cs := grid_cs (N₁:=n+1) (N₂:=M) (N₃:=M) (fun k => ‖f k‖) b (fun _ => norm_nonneg _)
    (fun k => by simp only [b]; split_ifs <;> norm_num)
  have bsq : ∑ k,b k^2=((univ.filter fun k => |Δ k| ≤ d).card:ℝ) := by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun k _ => by simp only [b]; split_ifs <;> norm_num
  have l1 := grid_l1_le (N₁:=n+1) (N₂:=M) (N₃:=M) (fun k => (Δ k:ℂ)*f k)
  rw [bsq,← cellLp_norm_sq,Real.sqrt_sq (norm_nonneg _)] at cs
  calc G⁻¹*∑ k,‖f k‖ ≤ G⁻¹*∑ k,(‖f k‖*b k+d⁻¹*‖(Δ k:ℂ)*f k‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => pt k) (by positivity)
    _ = G⁻¹*∑ k,‖f k‖*b k+d⁻¹*(G⁻¹*∑ k,‖(Δ k:ℂ)*f k‖) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]; ring
    _ ≤ _ := by
        rw [mul_comm (Real.sqrt _)]
        exact add_le_add cs (mul_le_mul_of_nonneg_left l1 (by positivity))

/-- A bounded kernel against the `ℓ¹` average. -/
theorem ker_l1 (f : SlabGrid n M → ℂ) (B : SlabGrid n M → SlabGrid n M → ℂ) {b : ℝ}
    (hB : ∀ k k',‖B k k'‖ ≤ b) :
    ‖(G:ℂ)⁻¹*∑ k,conj (f k)*((G:ℂ)⁻¹*∑ k',B k k'*f k')‖ ≤ b*(G⁻¹*∑ k,‖f k‖)^2 := by
  have G0 : (0:ℝ)<G := G_pos (N₁:=n+1) (N₂:=M) (N₃:=M)
  have gn : ‖(G:ℂ)⁻¹‖=G⁻¹ := ginv_norm (N₁:=n+1) (N₂:=M) (N₃:=M)
  have inner (k : SlabGrid n M) : ‖(G:ℂ)⁻¹*∑ k',B k k'*f k'‖ ≤ b*(G⁻¹*∑ k',‖f k'‖) := by
    rw [norm_mul,gn]
    calc _ ≤ G⁻¹*∑ k',b*‖f k'‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k' _ => ?_))
            (by positivity)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB k k') (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc _ ≤ G⁻¹*∑ k,‖f k‖*(b*(G⁻¹*∑ k',‖f k'‖)) := by
        rw [norm_mul,gn]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          (by positivity)
        rw [norm_mul,Complex.norm_conj]; exact mul_le_mul_of_nonneg_left (inner k) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **A multiplication with real part at least `c-e|Δ|`.** -/
theorem mul_re_lower (f A : SlabGrid n M → ℂ) (Δ : SlabGrid n M → ℝ) {c e : ℝ} (he : 0 ≤ e)
    (hA : ∀ k,c-e*|Δ k| ≤ (A k).re) :
    c*‖cL f‖^2-e*(‖cL f‖*‖cL (fun k => (Δ k:ℂ)*f k)‖) ≤ ((G:ℂ)⁻¹*∑ k,conj (f k)*(A k*f k)).re := by
  have G0 : (0:ℝ)<G := G_pos (N₁:=n+1) (N₂:=M) (N₃:=M)
  have re : ((G:ℂ)⁻¹*∑ k,conj (f k)*(A k*f k)).re=G⁻¹*∑ k,‖f k‖^2*(A k).re := by
    rw [show (G:ℂ)⁻¹=((G⁻¹:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show conj (f k)*(A k*f k)=A k*(conj (f k)*f k) by ring,Complex.conj_mul',← Complex.ofReal_pow,
      Complex.re_mul_ofReal]
    ring
  have l := grid_l1l1_le (N₁:=n+1) (N₂:=M) (N₃:=M) f (fun k => (Δ k:ℂ)*f k)
  rw [re,cellLp_norm_sq]
  calc c*(G⁻¹*∑ k,‖f k‖^2)-e*(‖cL f‖*‖cL (fun k => (Δ k:ℂ)*f k)‖)
      ≤ c*(G⁻¹*∑ k,‖f k‖^2)-e*(G⁻¹*∑ k,‖f k‖*‖(Δ k:ℂ)*f k‖) := by gcongr
    _ = G⁻¹*∑ k,‖f k‖^2*(c-e*|Δ k|) := by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hA k) (by positivity)) (by positivity)

end grid

/-! ## The loss rate as a limit of truncated time integrals -/

section lam

theorem Ioi_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E}
    (hF : IntegrableOn F (Ioi 0)) {H : ℝ} (hH : 0 ≤ H) :
    (∫ t in Ioi (0:ℝ),F t)-∫ t in (0:ℝ)..H,F t=∫ t in Ioi H,F t := by
  rw [intervalIntegral.integral_of_le hH,← Ioc_union_Ioi_eq_Ioi hH,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hF.mono_set Ioc_subset_Ioi_self)
      (hF.mono_set (Ioi_subset_Ioi hH))]
  abel

/-- The time integral defining `λ` converges uniformly in the wave vector. -/
theorem lam_tail (hν : 0<ν) {ε : ℝ} (hε : 0<ε) :
    ∃ H₀ ≥ (0:ℝ),∀ H ≥ H₀,∀ x : SlabWave,
      ‖(∫ t in Ioi (0:ℝ),EulerSum.oscillation208 ν t x)-∫ t in (0:ℝ)..H,EulerSum.oscillation208 ν t x‖ ≤ ε := by
  obtain ⟨b,bi,hb⟩ := EulerSum.majorant208 hν (ν:=ν)
  obtain ⟨H₁,hH₁⟩ := Metric.tendsto_atTop.1
    (intervalIntegral_tendsto_integral_Ioi (μ:=volume) (f:=b) (b:=fun H : ℝ => H) 0 bi tendsto_id) ε hε
  refine ⟨max H₁ 0,le_max_right _ _,fun H hH x => ?_⟩
  have H0 : 0 ≤ H := (le_max_right _ _).trans hH
  have oc : Continuous fun t => EulerSum.oscillation208 ν t x :=
    (EulerSum.oscillation_cont208 hν).curry_left
  have oi : IntegrableOn (fun t => EulerSum.oscillation208 ν t x) (Ioi 0) :=
    bi.mono' oc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hb t ht x).2)
  rw [Ioi_split oi H0]
  have bH : ∫ t in Ioi H,b t=(∫ t in Ioi (0:ℝ),b t)-∫ t in (0:ℝ)..H,b t := (Ioi_split bi H0).symm
  have d := hH₁ H ((le_max_left _ _).trans hH)
  rw [Real.dist_eq] at d
  calc _ ≤ ∫ t in Ioi H,b t := norm_integral_le_of_norm_le (IntegrableOn.mono_set bi (Ioi_subset_Ioi H0))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hb t (H0.trans_lt ht) x).2)
    _ ≤ ε := by rw [bH]; linarith [(abs_lt.1 d).1]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem gcube_re_cont (hν : 0<ν) {n M : ℕ} [NeZero M] (q : SlabGrid n M) :
    Continuous (fun t => 3*(EulerSum.gridCube205 ν t q).re*Real.cos (t*EulerSum.gridFreq ν q)) :=
  (continuous_const.mul (Complex.continuous_re.comp (cube_t_cont hν q))).mul
    (Real.continuous_cos.comp (continuous_id.mul continuous_const))

/-- **One leg of the multiplication integrates to at least `λ` minus `ε`** on the grid, for all large
times and then all large slabs. -/
theorem grid_lam (hν : 0<ν) (hm : Tendsto m atTop atTop) {ε : ℝ} (hε : 0<ε) :
    ∃ H₀ ≥ (0:ℝ),∀ H ≥ H₀,∀ᶠ n in atTop,∀ q : SlabGrid n (m n),
      EulerSum.loss208 ν (EulerSum.wpt q)-ε ≤
        ∫ t in (0:ℝ)..H,3*(EulerSum.gridCube205 ν t q).re*Real.cos (t*EulerSum.gridFreq ν q) := by
  obtain ⟨H₀,H0,hH⟩ := lam_tail hν (ε:=ε/6) (by positivity)
  refine ⟨H₀,H0,fun H hH' => ?_⟩
  have Hn : 0 ≤ H := H0.trans hH'
  set r := ε/(6*(H+1))
  filter_upwards [EulerSum.sample205 hν hm H (r:=r) (by positivity)] with n hs q
  set x := EulerSum.wpt q
  have tail := hH H hH' x
  have oc : Continuous fun t => EulerSum.oscillation208 ν t x :=
    (EulerSum.oscillation_cont208 hν).curry_left
  have L : EulerSum.loss208 ν x=(3*∫ t in Ioi (0:ℝ),EulerSum.oscillation208 ν t x).re := by
    rw [← EulerSum.loss_time208 hν x true,Complex.ofReal_re]; rfl
  have three : (3:ℂ)=((3:ℝ):ℂ) := by norm_num
  have ch : Continuous fun t => 3*(EulerSum.h205 ν t x).re*Real.cos (t*EulerSum.gridFreq ν q) :=
    (continuous_const.mul (Complex.continuous_re.comp (EulerSum.h_cont205 hν).curry_left)).mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have R : (3*∫ t in (0:ℝ)..H,EulerSum.oscillation208 ν t x).re=
      ∫ t in (0:ℝ)..H,3*(EulerSum.h205 ν t x).re*Real.cos (t*EulerSum.gridFreq ν q) := by
    rw [three,Complex.re_ofReal_mul,← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (oc.intervalIntegrable 0 H),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.reCLM_apply,EulerSum.oscillation208,Complex.re_ofReal_mul]
    rw [EulerSum.gridFreq_wpt]; ring
  have D1 : EulerSum.loss208 ν x-ε/2 ≤
      ∫ t in (0:ℝ)..H,3*(EulerSum.h205 ν t x).re*Real.cos (t*EulerSum.gridFreq ν q) := by
    rw [L,← R]
    have := Complex.abs_re_le_norm (3*(∫ t in Ioi (0:ℝ),EulerSum.oscillation208 ν t x)-
      3*∫ t in (0:ℝ)..H,EulerSum.oscillation208 ν t x)
    have n3 : ‖(3:ℂ)‖=3 := by norm_num
    rw [Complex.sub_re,← mul_sub,norm_mul,n3] at this
    linarith [(abs_le.1 this).2]
  have D2 : |(∫ t in (0:ℝ)..H,3*(EulerSum.gridCube205 ν t q).re*Real.cos (t*EulerSum.gridFreq ν q))-
      ∫ t in (0:ℝ)..H,3*(EulerSum.h205 ν t x).re*Real.cos (t*EulerSum.gridFreq ν q)| ≤ 3*r*H := by
    rw [← intervalIntegral.integral_sub ((gcube_re_cont hν q).intervalIntegrable 0 H) (ch.intervalIntegrable 0 H)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=3*r)
      (f:=fun t => 3*(EulerSum.gridCube205 ν t q).re*Real.cos (t*EulerSum.gridFreq ν q)-
        3*(EulerSum.h205 ν t x).re*Real.cos (t*EulerSum.gridFreq ν q)) fun t ht => by
      beta_reduce
      rw [uIoc_of_le Hn] at ht
      have a := hs t ⟨ht.1.le,ht.2⟩ q
      have b := Complex.abs_re_le_norm (EulerSum.gridCube205 ν t q-EulerSum.h205 ν t x)
      rw [Complex.sub_re] at b
      rw [Real.norm_eq_abs,show 3*(EulerSum.gridCube205 ν t q).re*Real.cos (t*EulerSum.gridFreq ν q)-
        3*(EulerSum.h205 ν t x).re*Real.cos (t*EulerSum.gridFreq ν q)=
        3*((EulerSum.gridCube205 ν t q).re-(EulerSum.h205 ν t x).re)*Real.cos (t*EulerSum.gridFreq ν q) by ring,
        abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      calc 3*|(EulerSum.gridCube205 ν t q).re-(EulerSum.h205 ν t x).re| * |Real.cos (t*EulerSum.gridFreq ν q)|
          ≤ 3*r*1 := by gcongr; exact b.trans a; exact Real.abs_cos_le_one _
        _ = 3*r := mul_one _
    rwa [sub_zero,abs_of_nonneg Hn,Real.norm_eq_abs] at this
  have rH : 3*r*H ≤ ε/2 := by
    simp only [r]
    rw [show 3*(ε/(6*(H+1)))*H=ε/2*(H/(H+1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  linarith [(abs_le.1 D2).1]

end lam

/-! ## The multiplication with one frequency for both legs, and the bounded kernel -/

section mult
variable {n M : ℕ} [NeZero M]

theorem pMul_re (hν : 0<ν) (t : ℝ) (p k : SlabGrid n M) :
    (EulerSum.pMul ν t p k).re=3*((EulerSum.gridCube205 ν t (p-k)).re*Real.cos (t*EulerSum.gridFreq ν k)+
      (EulerSum.gridCube205 ν t k).re*Real.cos (t*EulerSum.gridFreq ν (p-k))) := by
  unfold EulerSum.pMul
  set A := (EulerSum.gridCube205 ν t (p-k)).re
  set B := (EulerSum.gridCube205 ν t k).re
  have ha : EulerSum.gridCube205 ν t (p-k)=(A:ℂ) := (EulerSum.real_of_conj (EulerSum.gridCube_conj hν t (p-k))).symm
  have hb : EulerSum.gridCube205 ν t k=(B:ℂ) := (EulerSum.real_of_conj (EulerSum.gridCube_conj hν t k)).symm
  rw [ha,hb,EulerSum.eSym_eq,EulerSum.eSym_conj]
  set c := Real.cos (t*EulerSum.gridFreq ν k)
  set c' := Real.cos (t*EulerSum.gridFreq ν (p-k))
  set s := Real.sin (t*EulerSum.gridFreq ν k)
  set s' := Real.sin (t*EulerSum.gridFreq ν (p-k))
  have e : (3:ℂ)*((A:ℂ)*((c:ℂ)+(s:ℂ)*Complex.I)+(B:ℂ)*((c':ℂ)-(s':ℂ)*Complex.I))=
      ((3*(A*c+B*c'):ℝ):ℂ)+((3*(A*s-B*s'):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [e]; simp

/-- **The real part of the multiplication may use one frequency for both legs**: integrated up to `H`
it is at least the sum of the two one-leg integrals, up to the mismatch at `k`. -/
theorem pMul_int_lower (hν : 0<ν) {H Bh : ℝ} (hH : 0 ≤ H)
    (hB : ∀ t ∈ Icc 0 H,∀ q : SlabGrid n M,‖EulerSum.gridCube205 ν t q‖ ≤ Bh) (p k : SlabGrid n M) :
    (∫ t in (0:ℝ)..H,3*(EulerSum.gridCube205 ν t (p-k)).re*Real.cos (t*EulerSum.gridFreq ν (p-k)))+
      (∫ t in (0:ℝ)..H,3*(EulerSum.gridCube205 ν t k).re*Real.cos (t*EulerSum.gridFreq ν k))-
        6*Bh*H*H*|EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)| ≤
      (∫ t in (0:ℝ)..H,EulerSum.pMul ν t p k).re := by
  have Bh0 : 0 ≤ Bh := (norm_nonneg _).trans (hB 0 ⟨le_refl _,hH⟩ k)
  set Δ := EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)
  have cR : Continuous fun t => (EulerSum.pMul ν t p k).re := Complex.continuous_re.comp (pMul_t_cont hν p k)
  have re : (∫ t in (0:ℝ)..H,EulerSum.pMul ν t p k).re=∫ t in (0:ℝ)..H,(EulerSum.pMul ν t p k).re := by
    rw [← Complex.reCLM_apply,← Complex.reCLM.intervalIntegral_comp_comm ((pMul_t_cont hν p k).intervalIntegrable 0 H)]
    rfl
  rw [re,← intervalIntegral.integral_add ((gcube_re_cont hν _).intervalIntegrable 0 H)
    ((gcube_re_cont hν _).intervalIntegrable 0 H)]
  have D := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=6*Bh*H*|Δ|)
    (f:=fun t => (EulerSum.pMul ν t p k).re-
      (3*(EulerSum.gridCube205 ν t (p-k)).re*Real.cos (t*EulerSum.gridFreq ν (p-k))+
        3*(EulerSum.gridCube205 ν t k).re*Real.cos (t*EulerSum.gridFreq ν k))) fun t ht => by
    beta_reduce
    rw [uIoc_of_le hH] at ht
    have a := (Complex.abs_re_le_norm _).trans (hB t ⟨ht.1.le,ht.2⟩ (p-k))
    have b := (Complex.abs_re_le_norm _).trans (hB t ⟨ht.1.le,ht.2⟩ k)
    have c1 := Real.abs_cos_sub_cos_le (t*EulerSum.gridFreq ν k) (t*EulerSum.gridFreq ν (p-k))
    rw [← mul_sub,abs_mul,abs_of_pos ht.1] at c1
    have c2 : |Real.cos (t*EulerSum.gridFreq ν (p-k))-Real.cos (t*EulerSum.gridFreq ν k)| ≤ t*|Δ| := by
      rw [abs_sub_comm]; exact c1
    have tH : t*|Δ| ≤ H*|Δ| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    rw [pMul_re hν,Real.norm_eq_abs,show 3*((EulerSum.gridCube205 ν t (p-k)).re*Real.cos (t*EulerSum.gridFreq ν k)+
      (EulerSum.gridCube205 ν t k).re*Real.cos (t*EulerSum.gridFreq ν (p-k)))-
      (3*(EulerSum.gridCube205 ν t (p-k)).re*Real.cos (t*EulerSum.gridFreq ν (p-k))+
        3*(EulerSum.gridCube205 ν t k).re*Real.cos (t*EulerSum.gridFreq ν k))=
      3*((EulerSum.gridCube205 ν t (p-k)).re*(Real.cos (t*EulerSum.gridFreq ν k)-Real.cos (t*EulerSum.gridFreq ν (p-k))))+
      3*((EulerSum.gridCube205 ν t k).re*(Real.cos (t*EulerSum.gridFreq ν (p-k))-Real.cos (t*EulerSum.gridFreq ν k))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have p1 : |(EulerSum.gridCube205 ν t (p-k)).re| * |Real.cos (t*EulerSum.gridFreq ν k)-
        Real.cos (t*EulerSum.gridFreq ν (p-k))| ≤ Bh*(H*|Δ|) :=
      mul_le_mul a (c1.trans tH) (abs_nonneg _) Bh0
    have p2 : |(EulerSum.gridCube205 ν t k).re| * |Real.cos (t*EulerSum.gridFreq ν (p-k))-
        Real.cos (t*EulerSum.gridFreq ν k)| ≤ Bh*(H*|Δ|) :=
      mul_le_mul b (c2.trans tH) (abs_nonneg _) Bh0
    linarith
  beta_reduce at D
  have cS : Continuous fun t => 3*(EulerSum.gridCube205 ν t (p-k)).re*Real.cos (t*EulerSum.gridFreq ν (p-k))+
      3*(EulerSum.gridCube205 ν t k).re*Real.cos (t*EulerSum.gridFreq ν k) :=
    (gcube_re_cont hν (p-k)).add (gcube_re_cont hν k)
  rw [sub_zero,abs_of_nonneg hH,Real.norm_eq_abs,intervalIntegral.integral_sub (cR.intervalIntegrable 0 H)
    (cS.intervalIntegrable 0 H)] at D
  have := (abs_le.1 D).1
  have e : 6*Bh*H*|Δ| * H=6*Bh*H*H*|Δ| := by ring
  linarith

/-- **The compression integrated up to `H`** is the grid form of the integrated multiplication and
kernel. -/
theorem int_comp (hν : 0<ν) (H : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) :
    ∫ t in (0:ℝ)..H,EulerSum.compC ν t p g f=4*(slabVolume n M:ℂ)⁻¹*EulerSum.gridForm
      (fun k => ∫ t in (0:ℝ)..H,EulerSum.pMul ν t p k)
      (fun k k' => ∫ t in (0:ℝ)..H,EulerSum.pKer ν t p k k') g f := by
  simp_rw [EulerSum.comp_explicit hν]
  unfold EulerSum.gridForm
  set W := (slabVolume n M:ℂ)⁻¹
  have cM (k : SlabGrid n M) : Continuous fun t => conj (g k)*(EulerSum.pMul ν t p k*f k) :=
    continuous_const.mul ((pMul_t_cont hν p k).mul continuous_const)
  have cK (k k' : SlabGrid n M) : Continuous fun t => EulerSum.pKer ν t p k k'*f k' :=
    (pKer_t_cont hν p k k').mul continuous_const
  have cK2 (k : SlabGrid n M) : Continuous fun t => conj (g k)*(W*∑ k',EulerSum.pKer ν t p k k'*f k') :=
    continuous_const.mul (continuous_const.mul (continuous_finset_sum _ fun k' _ => cK k k'))
  have c1 : Continuous fun t => W*∑ k,conj (g k)*(EulerSum.pMul ν t p k*f k) :=
    continuous_const.mul (continuous_finset_sum _ fun k _ => cM k)
  have c2 : Continuous fun t => W*∑ k,conj (g k)*(W*∑ k',EulerSum.pKer ν t p k k'*f k') :=
    continuous_const.mul (continuous_finset_sum _ fun k _ => cK2 k)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (c1.intervalIntegrable 0 H)
    (c2.intervalIntegrable 0 H),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum fun k _ => (cM k).intervalIntegrable 0 H,
    intervalIntegral.integral_finset_sum fun k _ => (cK2 k).intervalIntegrable 0 H]
  congr 3
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum fun k' _ => (cK k k').intervalIntegrable 0 H]
    congr 2
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [intervalIntegral.integral_mul_const]

end mult

section bounds
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- The grid cube is bounded on a time window, for all large slabs. -/
theorem cube_bound (hν : 0<ν) (hm : Tendsto m atTop atTop) (H : ℝ) :
    ∃ Bh ≥ (0:ℝ),∀ᶠ n in atTop,∀ t ∈ Icc 0 H,∀ q : SlabGrid n (m n),‖EulerSum.gridCube205 ν t q‖ ≤ Bh := by
  obtain ⟨C,C0,hC⟩ := EulerSum.h_decay205 hν (ν:=ν)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [EulerSum.sample205 hν hm H (r:=1) one_pos] with n hs t ht q
  have a := hC t ht.1 (EulerSum.wpt q)
  have b : (1+t)^(-(7:ℝ)/6) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by norm_num)
  have c := hs t ht q
  calc _ = ‖(EulerSum.gridCube205 ν t q-EulerSum.h205 ν t (EulerSum.wpt q))+EulerSum.h205 ν t (EulerSum.wpt q)‖ := by
        rw [sub_add_cancel]
    _ ≤ 1+C*1 := (norm_add_le _ _).trans (add_le_add c (a.trans (mul_le_mul_of_nonneg_left b C0.le)))
    _ = C+1 := by ring

/-- The fibre kernel is bounded on a time window, uniformly in the fibre, for all large slabs. -/
theorem ker_bound (hν : 0<ν) (hm : Tendsto m atTop atTop) (H : ℝ) :
    ∃ Kb ≥ (0:ℝ),∀ᶠ n in atTop,∀ t ∈ Icc 0 H,∀ p k k' : SlabGrid n (m n),‖EulerSum.pKer ν t p k k'‖ ≤ Kb := by
  obtain ⟨Bc,hBc⟩ := (((isCompact_Icc (a:=(0:ℝ)) (b:=H)).prod (isCompact_univ (X:=SlabWave × SlabWave))).prod
    (isCompact_univ (X:=SlabWave))).exists_bound_of_continuousOn (cQ_cont hν).continuousOn
  refine ⟨9/2*(|Bc|+4*ν⁻¹^2),by positivity,?_⟩
  filter_upwards [sqSym_sample hν hm H (r:=1) one_pos] with n hs t ht p k k'
  have s := pQ_sample hν t (hs t ht) p k k'
  have c := hBc ((t,(EulerSum.wpt k,EulerSum.wpt k')),EulerSum.wpt p) ⟨⟨ht,mem_univ _⟩,mem_univ _⟩
  have q : ‖EulerSum.pQ ν t p k k'‖ ≤ |Bc|+4*ν⁻¹^2 := by
    calc _ = ‖(EulerSum.pQ ν t p k k'-cQ ν t (EulerSum.wpt p) (EulerSum.wpt k) (EulerSum.wpt k'))+
          cQ ν t (EulerSum.wpt p) (EulerSum.wpt k) (EulerSum.wpt k')‖ := by rw [sub_add_cancel]
      _ ≤ 4*ν⁻¹^2*1+|Bc| := (norm_add_le _ _).trans (add_le_add s (c.trans (le_abs_self _)))
      _ = _ := by ring
  unfold EulerSum.pKer
  rw [norm_mul,norm_neg,show (9/2:ℂ)=((9/2:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  gcongr

end bounds

/-! ## The outer region -/

section outer
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- **The outer region of le:return-positive**: for every lower bound `lam` of the loss rate `λ` and
every `ε>0`, for all large `H` and every `η>0` there is `C` such that, for all large slabs, on every
fibre with total momentum `(p₁,0,0)`, `|p|≥η`, the real part of the compression integrated up to `H`
is at least `4/V` times `(2 lam-ε)‖f_p‖²-C‖(Ω(k)-Ω(p-k))f_p‖²`. -/
theorem outer_fibre (hν : 0<ν) (hm : Tendsto m atTop atTop) {lam : ℝ}
    (hlam : ∀ x,lam ≤ EulerSum.loss208 ν x) {ε : ℝ} (hε : 0<ε) :
    ∃ H₀ ≥ (0:ℝ),∀ H ≥ H₀,∀ η>0,∃ C,∀ᶠ n in atTop,∀ p : SlabGrid n (m n),p.2=0 → η ≤ ‖EulerSum.wpt p‖ →
      ∀ f : SlabGrid n (m n) → ℂ,
        4*(slabVolume n (m n))⁻¹*((2*lam-ε)*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖^2-
          C*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n)
            (fun k => ((EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k):ℝ):ℂ)*f k)‖^2) ≤
        (∫ t in (0:ℝ)..H,EulerSum.compC ν t p f f).re := by
  obtain ⟨H₀,H0,hH₀⟩ := grid_lam hν hm (ε:=ε/8) (by positivity)
  refine ⟨H₀,H0,fun H hH η hη => ?_⟩
  have Hn : 0 ≤ H := H0.trans hH
  obtain ⟨Bh,Bh0,hBh⟩ := cube_bound hν hm H
  obtain ⟨Kb,Kb0,hKb⟩ := ker_bound hν hm H
  have s0 : 0<Real.sin (min η π/2) := outer_sin_pos hη
  have KH0 : 0 ≤ Kb*H := mul_nonneg Kb0 Hn
  have c0 : 0<mmc ν := mmc_pos
  have d0 : 0<ε*mmc ν*Real.sin (min η π/2)/(24*(Kb*H+1)) := by positivity
  have e0 : 0 ≤ 6*Bh*H*H := by positivity
  refine ⟨(6*Bh*H*H)^2/ε+2*(Kb*H)/(ε*mmc ν*Real.sin (min η π/2)/(24*(Kb*H+1)))^2,?_⟩
  obtain ⟨N0,hN0⟩ := exists_nat_gt (40*(Kb*H)/ε)
  filter_upwards [hH₀ H hH,hBh,hKb,eventually_ge_atTop N0] with n hl hb hk hn p hp hpη f
  set s := Real.sin (min η π/2)
  set KH := Kb*H
  set d := ε*mmc ν*s/(24*(KH+1))
  set e := 6*Bh*H*H
  have G0 : (0:ℝ)<(((n+1)*m n*m n:ℕ):ℝ) := G_pos (N₁:=n+1) (N₂:=m n) (N₃:=m n)
  -- the multiplication
  have hA (k : SlabGrid n (m n)) :
      2*(lam-ε/8)-e*|EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)| ≤
        (∫ t in (0:ℝ)..H,EulerSum.pMul ν t p k).re := by
    have := pMul_int_lower hν Hn hb p k
    have l1 := hl (p-k); have l2 := hl k
    have m1 := hlam (EulerSum.wpt (p-k)); have m2 := hlam (EulerSum.wpt k)
    linarith
  have Mlow := mul_re_lower (n:=n) (M:=m n) f (fun k => ∫ t in (0:ℝ)..H,EulerSum.pMul ν t p k)
    (fun k => EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)) e0 hA
  -- the kernel
  have hB (k k' : SlabGrid n (m n)) : ‖∫ t in (0:ℝ)..H,EulerSum.pKer ν t p k k'‖ ≤ KH := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=Kb)
      (f:=fun t => EulerSum.pKer ν t p k k') fun t ht => by
        rw [uIoc_of_le Hn] at ht; exact hk t ⟨ht.1.le,ht.2⟩ p k k'
    rwa [sub_zero,abs_of_nonneg Hn] at this
  have Kup := ker_l1 (n:=n) (M:=m n) f (fun k k' => ∫ t in (0:ℝ)..H,EulerSum.pKer ν t p k k') hB
  have d0' : 0<d := d0
  have L1 := l1_split (n:=n) (M:=m n) (fun k => EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)) d0' f
  -- the count
  have cnt := mismatch_count hν p hp s0 (outer_sin p hp hη hpη) d0'.le
  beta_reduce at Mlow Kup L1
  set fr := (((n+1)*m n*m n:ℕ):ℝ)⁻¹*((univ.filter fun k : SlabGrid n (m n) =>
    |EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k)| ≤ d).card:ℝ) with hfr
  have fr0 : 0 ≤ fr := by positivity
  have N1 : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have frle : fr ≤ 3*(d/(mmc ν*s))+5/((n+1:ℕ):ℝ) := by
    have Mpos : (0:ℝ)<(m n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc fr ≤ (((n+1)*m n*m n:ℕ):ℝ)⁻¹*((3*((n+1:ℕ):ℝ)*(d/(mmc ν*s))+5)*(m n:ℝ)^2) :=
          mul_le_mul_of_nonneg_left cnt (by positivity)
      _ = _ := by push_cast; field_simp
  have i1 : 6*KH*(d/(mmc ν*s)) ≤ ε/4 := by
    rw [show 6*KH*(d/(mmc ν*s))=ε/4*(KH/(KH+1)) by simp only [d]; field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have i2 : 10*KH/((n+1:ℕ):ℝ) ≤ ε/4 := by
    have h1 : 40*KH/ε<((n+1:ℕ):ℝ) := by
      have : (N0:ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    rw [div_lt_iff₀ hε] at h1
    rw [div_le_iff₀ N1]; linarith
  have i3 : 2*KH*fr ≤ ε/2 := by
    calc 2*KH*fr ≤ 2*KH*(3*(d/(mmc ν*s))+5/((n+1:ℕ):ℝ)) := mul_le_mul_of_nonneg_left frle (by positivity)
      _ = 6*KH*(d/(mmc ν*s))+10*KH/((n+1:ℕ):ℝ) := by ring
      _ ≤ ε/4+ε/4 := add_le_add i1 i2
      _ = ε/2 := by ring
  -- assemble
  rw [int_comp hν H p f f,show (4:ℂ)*(slabVolume n (m n):ℂ)⁻¹=((4*(slabVolume n (m n))⁻¹:ℝ):ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by have := slab_volume_pos (n:=n) (M:=m n); positivity)
  unfold EulerSum.gridForm
  rw [vol_eq,Complex.add_re]
  set a := ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖
  set b := ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n)
    (fun k => ((EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k):ℝ):ℂ)*f k)‖
  set L := (((n+1)*m n*m n:ℕ):ℝ)⁻¹*∑ k,‖f k‖
  set K := ((((n+1)*m n*m n:ℕ):ℝ):ℂ)⁻¹*∑ k,conj (f k)*(((((n+1)*m n*m n:ℕ):ℝ):ℂ)⁻¹*
    ∑ k',(∫ t in (0:ℝ)..H,EulerSum.pKer ν t p k k')*f k')
  have Kre : -‖K‖ ≤ K.re := by linarith [(abs_le.1 (Complex.abs_re_le_norm K)).1]
  have L0 : 0 ≤ L := by positivity
  have a0 : 0 ≤ a := norm_nonneg _
  have b0 : 0 ≤ b := norm_nonneg _
  have Lsq : L^2 ≤ 2*fr*a^2+2*(d⁻¹*b)^2 := by
    have h := pow_le_pow_left₀ L0 L1 2
    have sq : (Real.sqrt fr*a)^2=fr*a^2 := by rw [mul_pow,Real.sq_sqrt fr0]
    nlinarith [sq_nonneg (Real.sqrt fr*a-d⁻¹*b)]
  have h1 : KH*L^2 ≤ 2*KH*fr*a^2+2*KH/d^2*b^2 := by
    have := mul_le_mul_of_nonneg_left Lsq KH0
    have e2 : KH*(2*fr*a^2+2*(d⁻¹*b)^2)=2*KH*fr*a^2+2*KH/d^2*b^2 := by field_simp
    linarith
  have h2 : 2*KH*fr*a^2 ≤ ε/2*a^2 := mul_le_mul_of_nonneg_right i3 (sq_nonneg a)
  have h3 : e*(a*b) ≤ ε/4*a^2+e^2/ε*b^2 := by
    have id : ε/4*a^2+e^2/ε*b^2-e*(a*b)=(ε*a-2*e*b)^2/(4*ε) := by field_simp; ring
    have := div_nonneg (sq_nonneg (ε*a-2*e*b)) (by positivity : (0:ℝ) ≤ 4*ε)
    linarith
  have e3 : (e^2/ε+2*KH/d^2)*b^2=e^2/ε*b^2+2*KH/d^2*b^2 := by ring
  nlinarith [Mlow,Kup,Kre,h1,h2,h3,e3]

end outer

end
end SlabHeat3D
