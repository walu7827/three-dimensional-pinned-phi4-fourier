import SlabHeat3D.Pos208Minimum

/-!
# M4: the weighted return, the triple lattice sum

directional.tex, eq:dir-J and the end of the proof of le:dir-return: the weighted kernel is the
time integral of `h_t`, "a convolution of three factors `∑_σa_σe^{iσtΩ}/(2Ω²)`" (dressed.tex,
le:lambda), and "the dispersive bound gives an integrable tail". Here two legs carry weights and
the third is the bare link `cos(tΩ)/Ω²`; the dispersive bound is used on the bare leg only, and the
two weighted legs are paid in `ℓ²` (Parseval). This is the generalization of `cube_test208` and
`h_decay205` to three different factors.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
local notation "Fn" => PacketPoint → ℂ

open private approximate_row from SlabHeat3D.BareClosedRows
open private step_neg205 from SlabHeat3D.Haar205Even

/-- `∑_h e^{-ihk}\hat B(h)\hat C(h)\hat D(h)`. -/
def triSum (B C D : Fn) (k : SlabWave) :=
  ∑' h : RelativeStep,stepWave (-h) k*(localCoefficient B 0 h*localCoefficient C 0 h*localCoefficient D 0 h)

theorem tri_fin {ι : Type*} (s : Finset ι) (a b d : ι → ℂ) {M A B : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i,‖d i‖ ≤ M) (la : ∑ i ∈ s,‖a i‖^2 ≤ A) (lb : ∑ i ∈ s,‖b i‖^2 ≤ B) :
    ∑ i ∈ s,‖a i*b i*d i‖ ≤ M*((A+B)/2) := by
  calc ∑ i ∈ s,‖a i*b i*d i‖ ≤ ∑ i ∈ s,M*((‖a i‖^2+‖b i‖^2)/2) := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul,norm_mul]
        have := hd i
        have h1 : ‖a i‖*‖b i‖ ≤ (‖a i‖^2+‖b i‖^2)/2 := by nlinarith [sq_nonneg (‖a i‖-‖b i‖)]
        calc ‖a i‖*‖b i‖*‖d i‖ ≤ (‖a i‖^2+‖b i‖^2)/2*M :=
              mul_le_mul h1 this (norm_nonneg _) (by positivity)
          _=_ := by ring
    _=M*((∑ i ∈ s,‖a i‖^2+∑ i ∈ s,‖b i‖^2)/2) := by rw [← mul_sum,← sum_div,sum_add_distrib]
    _ ≤ _ := by gcongr

variable {B C D : Fn} {KB KC KD : ℝ}

theorem tri_partial (cB : Continuous fun k : SlabWave => B (0,k)) (cC : Continuous fun k : SlabWave => C (0,k))
    (pB : 0 ≤ KB) (pC : 0 ≤ KC) (bB : ∀ k,‖B (0,k)‖ ≤ KB) (bC : ∀ k,‖C (0,k)‖ ≤ KC)
    {M : ℝ} (hM : 0 ≤ M) (hD : ∀ h,‖localCoefficient D 0 h‖ ≤ M) (k : SlabWave) (s : Finset RelativeStep) :
    ∑ h ∈ s,‖stepWave (-h) k*(localCoefficient B 0 h*localCoefficient C 0 h*localCoefficient D 0 h)‖ ≤
      M*((KB^2+KC^2)/2) := by
  simp only [norm_mul (stepWave _ _),wave_unit205,one_mul]
  exact tri_fin s _ _ _ hM hD (mass205 cB pB bB s) (mass205 cC pC bC s)

theorem tri_summable (cB : Continuous fun k : SlabWave => B (0,k)) (cC : Continuous fun k : SlabWave => C (0,k))
    (pB : 0 ≤ KB) (pC : 0 ≤ KC) (bB : ∀ k,‖B (0,k)‖ ≤ KB) (bC : ∀ k,‖C (0,k)‖ ≤ KC)
    {M : ℝ} (hM : 0 ≤ M) (hD : ∀ h,‖localCoefficient D 0 h‖ ≤ M) (k : SlabWave) :
    Summable fun h : RelativeStep =>
      stepWave (-h) k*(localCoefficient B 0 h*localCoefficient C 0 h*localCoefficient D 0 h) :=
  Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _)
    (tri_partial cB cC pB pC bB bC hM hD k))

/-- `|∑_h e^{-ihk}\hat B\hat C\hat D|\le\sup|\hat D|\cdot(K_B^2+K_C^2)/2`. -/
theorem tri_bound (cB : Continuous fun k : SlabWave => B (0,k)) (cC : Continuous fun k : SlabWave => C (0,k))
    (pB : 0 ≤ KB) (pC : 0 ≤ KC) (bB : ∀ k,‖B (0,k)‖ ≤ KB) (bC : ∀ k,‖C (0,k)‖ ≤ KC)
    {M : ℝ} (hM : 0 ≤ M) (hD : ∀ h,‖localCoefficient D 0 h‖ ≤ M) (k : SlabWave) :
    ‖triSum B C D k‖ ≤ M*((KB^2+KC^2)/2) := by
  apply le_of_tendsto (tri_summable cB cC pB pC bB bC hM hD k).hasSum.norm
  filter_upwards with s
  exact (norm_sum_le _ _).trans (tri_partial cB cC pB pC bB bC hM hD k s)

/-- **The triple convolution against an outer test** (generalizes `cube_test208`). -/
theorem tri_test {f : SlabWave → ℂ} (c : Continuous f) (cB : Continuous fun k : SlabWave => B (0,k))
    (cC : Continuous fun k : SlabWave => C (0,k)) (cD : Continuous fun k : SlabWave => D (0,k))
    (pB : 0 ≤ KB) (pC : 0 ≤ KC) (pD : 0 ≤ KD) (bB : ∀ k,‖B (0,k)‖ ≤ KB) (bC : ∀ k,‖C (0,k)‖ ≤ KC)
    (bD : ∀ k,‖D (0,k)‖ ≤ KD) :
    (∫ k,f k*triSum B C D k ∂waveLaw)=
      ∫ k,f k.1*B (0,k.2.1)*C (0,k.2.2)*D (0,lastWave k) ∂freeLaw := by
  let F := fun x : PacketPoint => f x.2
  obtain ⟨K0,k0,A0,a0⟩ := approximate_row (f:=F) 0 c
  obtain ⟨K1,k1,A1,a1⟩ := approximate_row (f:=B) 0 cB
  obtain ⟨K2,k2,A2,a2⟩ := approximate_row (f:=C) 0 cC
  obtain ⟨K3,k3,A3,a3⟩ := approximate_row (f:=D) 0 cD
  have hK : 0 ≤ K0+K1+K2+K3 := by positivity
  have r0 : RowApprox 0 (K0+K1+K2+K3) A0 F :=
    ⟨a0.1,fun n k => (a0.2.1 n k).trans (by linarith),a0.2.2⟩
  have r1 : RowApprox 0 (K0+K1+K2+K3) A1 B :=
    ⟨a1.1,fun n k => (a1.2.1 n k).trans (by linarith),a1.2.2⟩
  have r2 : RowApprox 0 (K0+K1+K2+K3) A2 C :=
    ⟨a2.1,fun n k => (a2.2.1 n k).trans (by linarith),a2.2.2⟩
  have r3 : RowApprox 0 (K0+K1+K2+K3) A3 D :=
    ⟨a3.1,fun n k => (a3.2.1 n k).trans (by linarith),a3.2.2⟩
  refine Eq.trans ?_ (closed_limit hK r0 r1 r2 r3).2
  have hM : ∀ h,‖localCoefficient D 0 h‖ ≤ KD := coeff_bound205 cD pD bD
  let z := fun h => localCoefficient B 0 h*localCoefficient C 0 h*localCoefficient D 0 h
  let u := fun h k => f k*(stepWave (-h) k*z h)
  have i (h) : Integrable (u h) waveLaw :=
    (show Continuous (u h) by unfold u stepWave; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have sum : Summable (fun h => ∫ k,‖u h k‖ ∂waveLaw) := by
    have q := (tri_summable cB cC pB pC bB bC pD hM 0).norm
    simp only [norm_mul (stepWave _ _),wave_unit205,one_mul] at q
    simp only [u,norm_mul,wave_unit205,one_mul,integral_mul_const]
    refine (q.mul_left (∫ k,‖f k‖ ∂waveLaw)).congr fun h => ?_
    simp only [z,norm_mul]
  change (∫ k,f k*(∑' h,stepWave (-h) k*z h) ∂waveLaw)=_
  simp_rw [←tsum_mul_left]
  rw [←integral_tsum_of_summable_integral_norm i sum,localFour]
  refine tsum_congr fun h => ?_
  change (∫ k,u h k ∂waveLaw)=_
  simp only [localCoefficient,u,z,F,step_neg205,←mul_assoc,integral_mul_const]

theorem coeff_sub_tri (cB : Continuous fun k : SlabWave => B (0,k)) {B' : Fn}
    (cB' : Continuous fun k : SlabWave => B' (0,k)) (h : RelativeStep) :
    localCoefficient B 0 h-localCoefficient B' 0 h=localCoefficient (B-B') 0 h := by
  unfold localCoefficient
  have u : Continuous (fun k => conj (stepWave h k)) := by unfold stepWave; fun_prop
  have i : Integrable (fun k => B (0,k)*conj (stepWave h k)) waveLaw := bare_wave_integrable (cB.mul u)
  have j : Integrable (fun k => B' (0,k)*conj (stepWave h k)) waveLaw := bare_wave_integrable (cB'.mul u)
  rw [←integral_sub i j]
  simp only [Pi.sub_apply,sub_mul]

/-- **Stability of the triple sum**: with all six factors bounded by `K` and the three differences
by `δ`, `|triSum B C D-triSum B' C' D'|≤3δK²`. -/
theorem tri_error {B' C' D' : Fn} {K δ : ℝ} (pK : 0 ≤ K) (pδ : 0 ≤ δ)
    (cB : Continuous fun k : SlabWave => B (0,k)) (cC : Continuous fun k : SlabWave => C (0,k))
    (cD : Continuous fun k : SlabWave => D (0,k)) (cB' : Continuous fun k : SlabWave => B' (0,k))
    (cC' : Continuous fun k : SlabWave => C' (0,k)) (cD' : Continuous fun k : SlabWave => D' (0,k))
    (bB : ∀ k,‖B (0,k)‖ ≤ K) (bC : ∀ k,‖C (0,k)‖ ≤ K) (bD : ∀ k,‖D (0,k)‖ ≤ K)
    (bB' : ∀ k,‖B' (0,k)‖ ≤ K) (bC' : ∀ k,‖C' (0,k)‖ ≤ K) (bD' : ∀ k,‖D' (0,k)‖ ≤ K)
    (eB : ∀ k,‖B (0,k)-B' (0,k)‖ ≤ δ) (eC : ∀ k,‖C (0,k)-C' (0,k)‖ ≤ δ) (eD : ∀ k,‖D (0,k)-D' (0,k)‖ ≤ δ)
    (k : SlabWave) : ‖triSum B C D k-triSum B' C' D' k‖ ≤ 3*(δ*K^2) := by
  have sD := coeff_bound205 cD pK bD
  have s1 := tri_summable cB cC pK pK bB bC pK sD k
  have s2 := tri_summable cB' cC' pK pK bB' bC' pK (coeff_bound205 cD' pK bD') k
  apply le_of_tendsto (s1.hasSum.sub s2.hasSum).norm
  filter_upwards with s
  refine (norm_sum_le _ _).trans ?_
  set b := fun h => localCoefficient B 0 h; set c := fun h => localCoefficient C 0 h
  set d := fun h => localCoefficient D 0 h; set b' := fun h => localCoefficient B' 0 h
  set c' := fun h => localCoefficient C' 0 h; set d' := fun h => localCoefficient D' 0 h
  have dB : ∀ h,‖b h-b' h‖ ≤ δ := fun h => by
    rw [coeff_sub_tri cB cB']; exact coeff_bound205 (cB.sub cB') pδ eB h
  have dC : ∀ h,‖c h-c' h‖ ≤ δ := fun h => by
    rw [coeff_sub_tri cC cC']; exact coeff_bound205 (cC.sub cC') pδ eC h
  have dD : ∀ h,‖d h-d' h‖ ≤ δ := fun h => by
    rw [coeff_sub_tri cD cD']; exact coeff_bound205 (cD.sub cD') pδ eD h
  have t1 := tri_fin s c d (fun h => b h-b' h) pδ dB (mass205 cC pK bC s) (mass205 cD pK bD s)
  have t2 := tri_fin s b' d (fun h => c h-c' h) pδ dC (mass205 cB' pK bB' s) (mass205 cD pK bD s)
  have t3 := tri_fin s b' c' (fun h => d h-d' h) pδ dD (mass205 cB' pK bB' s) (mass205 cC' pK bC' s)
  calc ∑ h ∈ s,‖stepWave (-h) k*(b h*c h*d h)-stepWave (-h) k*(b' h*c' h*d' h)‖
      ≤ ∑ h ∈ s,(‖c h*d h*(b h-b' h)‖+‖b' h*d h*(c h-c' h)‖+‖b' h*c' h*(d h-d' h)‖) := by
        refine sum_le_sum fun h _ => ?_
        rw [← mul_sub,norm_mul,wave_unit205,one_mul,
          show b h*c h*d h-b' h*c' h*d' h=c h*d h*(b h-b' h)+b' h*d h*(c h-c' h)+b' h*c' h*(d h-d' h) by ring]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _ |>.trans_eq (by ring))
    _ ≤ δ*((K^2+K^2)/2)+δ*((K^2+K^2)/2)+δ*((K^2+K^2)/2) := by
        rw [sum_add_distrib,sum_add_distrib]; linarith
    _=3*(δ*K^2) := by ring

variable {ν : ℝ} (p : 0<ν)

/-- A weighted link `g(k)cos(tΩ(k))/Ω(k)²`. -/
def wlink (ν : ℝ) (g : SlabWave → ℂ) (t : ℝ) : Fn := fun x => g x.2*link205 ν t x

/-- The weighted `h_t`: legs `g_1`, `g_2` and one bare leg. -/
def hW (ν : ℝ) (g1 g2 : SlabWave → ℂ) (t : ℝ) (k : SlabWave) :=
  triSum (wlink ν g1 t) (wlink ν g2 t) (link205 ν t) k

variable {g1 g2 : SlabWave → ℂ} {G1 G2 : ℝ}

include p in
theorem wlink_cont {g : SlabWave → ℂ} (cg : Continuous g) :
    Continuous fun x : ℝ × SlabWave => wlink ν g x.1 (0,x.2) :=
  (cg.comp continuous_snd).mul (link_cont205 p)

include p in
theorem wlink_bound {g : SlabWave → ℂ} {G : ℝ} (bg : ∀ k,‖g k‖ ≤ G) (t : ℝ) (k : SlabWave) :
    ‖wlink ν g t (0,k)‖ ≤ G*(1/ν^2) := by
  rw [wlink,norm_mul]
  exact mul_le_mul (bg k) (link_bound205 p t k) (norm_nonneg _) ((norm_nonneg _).trans (bg k))

include p in
/-- **The dispersive bound for the weighted `h_t`**, from the bare leg only. -/
theorem hW_decay (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (b1 : ∀ k,‖g1 k‖ ≤ G1) (b2 : ∀ k,‖g2 k‖ ≤ G2) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0 ≤ t → ∀ k,‖hW ν g1 g2 t k‖ ≤ C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨D,d,a⟩ := bare_position_decay p
  set Q := ((G1*(1/ν^2))^2+(G2*(1/ν^2))^2)/2
  refine ⟨D*Q+1,by positivity,fun t ht k => ?_⟩
  have hw := dispersion_weight_pos ht
  have hM : ∀ h,‖localCoefficient (link205 ν t) 0 h‖ ≤ D/dispersionWeight t := fun h => by
    rw [le_div_iff₀ hw,mul_comm]; exact a t ht 0 h
  have := tri_bound (wlink_cont p c1).curry_right (wlink_cont p c2).curry_right (by positivity)
    (by positivity) (wlink_bound p b1 t) (wlink_bound p b2 t) (by positivity) hM k
  have e : D/dispersionWeight t=D*(1+t)^(-(7:ℝ)/6) := by
    rw [dispersionWeight,neg_div,Real.rpow_neg (by linarith),div_eq_mul_inv]
  rw [hW]
  calc _ ≤ D/dispersionWeight t*Q := this
    _=(D*Q)*(1+t)^(-(7:ℝ)/6) := by rw [e]; ring
    _ ≤ _ := by have := Real.rpow_nonneg (show (0:ℝ) ≤ 1+t by linarith) (-(7:ℝ)/6); nlinarith

include p in
theorem hW_slice (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (b1 : ∀ k,‖g1 k‖ ≤ G1) (b2 : ∀ k,‖g2 k‖ ≤ G2) (t : ℝ) : Continuous (hW ν g1 g2 t) := by
  have cl : Continuous fun k : SlabWave => link205 ν t (0,k) := (link_cont205 p).curry_right
  have s := (tri_summable (wlink_cont p c1).curry_right (wlink_cont p c2).curry_right (by positivity)
    (by positivity) (wlink_bound p b1 t) (wlink_bound p b2 t) (by positivity : (0:ℝ) ≤ 1/ν^2)
    (coeff_bound205 cl (by positivity) (link_bound205 p t)) 0).norm
  unfold hW triSum
  apply continuous_tsum _ s
  · intro h k
    simp only [norm_mul (stepWave _ _),wave_unit205,one_mul,le_refl]
  · intro h
    unfold stepWave
    fun_prop

include p in
/-- **Joint continuity of the weighted `h_t`.** -/
theorem hW_cont (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (b1 : ∀ k,‖g1 k‖ ≤ G1) (b2 : ∀ k,‖g2 k‖ ≤ G2) :
    Continuous fun x : ℝ × SlabWave => hW ν g1 g2 x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,k⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  set G := G1+G2+1
  set K := G*(1/ν^2)
  have hK : 0<K := by positivity
  set δ := ε/2/(3*K^2)/G
  have d : 0<δ := by positivity
  have u : Tendsto Prod.fst (𝓝 (t,k)) (𝓝 t) := continuous_fst.continuousAt
  have v : Tendsto (fun x : ℝ × SlabWave => hW ν g1 g2 t x.2) (𝓝 (t,k)) (𝓝 (hW ν g1 g2 t k)) :=
    ((hW_slice p c1 c2 p1 p2 b1 b2 t).comp continuous_snd).continuousAt
  filter_upwards [u.eventually (link_near205 p t d),
    Metric.tendsto_nhds.mp v (ε/2) (by positivity)] with x hx hy
  refine (dist_triangle _ (hW ν g1 g2 t x.2) _).trans_lt ?_
  have hb : ∀ {g : SlabWave → ℂ} {Gg : ℝ},(∀ k,‖g k‖ ≤ Gg) → Gg ≤ G → ∀ s k,‖wlink ν g s (0,k)‖ ≤ K :=
    fun bg hG s k => (wlink_bound p bg s k).trans
      (mul_le_mul_of_nonneg_right hG (by positivity))
  have hl : ∀ s k,‖link205 ν s (0,k)‖ ≤ K := fun s k =>
    (link_bound205 p s k).trans (by rw [show K=G*(1/ν^2) from rfl]; nlinarith [show (0:ℝ) < 1/ν^2 by positivity])
  have he : ∀ {g : SlabWave → ℂ} {Gg : ℝ},(∀ k,‖g k‖ ≤ Gg) → Gg ≤ G → ∀ k,
      ‖wlink ν g x.1 (0,k)-wlink ν g t (0,k)‖ ≤ G*δ := fun bg hG k => by
    rw [wlink,wlink,← mul_sub,norm_mul]
    exact mul_le_mul ((bg k).trans hG) (hx k) (norm_nonneg _) (by positivity)
  have hel : ∀ k,‖link205 ν x.1 (0,k)-link205 ν t (0,k)‖ ≤ G*δ := fun k =>
    (hx k).trans (le_mul_of_one_le_left d.le (by linarith))
  have b : dist (hW ν g1 g2 x.1 x.2) (hW ν g1 g2 t x.2) ≤ ε/2 := by
    rw [dist_eq_norm]
    refine (tri_error hK.le (by positivity) (wlink_cont p c1).curry_right (wlink_cont p c2).curry_right
      (link_cont205 p).curry_right (wlink_cont p c1).curry_right (wlink_cont p c2).curry_right
      (link_cont205 p).curry_right (hb b1 (by linarith) _) (hb b2 (by linarith) _) (hl _)
      (hb b1 (by linarith) _) (hb b2 (by linarith) _) (hl _) (he b1 (by linarith)) (he b2 (by linarith))
      hel x.2).trans_eq ?_
    have hG : G ≠ 0 := by positivity
    simp only [δ]; field_simp
  exact (add_lt_add_of_le_of_lt b hy).trans_eq (add_halves ε)

end
end SlabHeat3D.EulerSum
