import SlabHeat3D.M4DirSlabStrict
import SlabHeat3D.M4DirStrictPert

/-!
# M4: symbols and their approximation

directional.tex, eq:dir-symbol: a *symbol* is `a_s(t,x,k)=Ω(k)^2E(t,x,k)+sΩ(k)O(t,x,k)`, "a finite sum
of products of smooth functions of `(t,x)` with trigonometric polynomials in `k`, even for `E` and
odd for `O`, so that `a_{-s}(t,x,-k)=a_s(t,x,k)`"; read on unsigned waves `a(k)=a_+(k)`,
`a_-(k)=a(-k)`. The proof of le:dir-strict: "Approximate `g` with its first derivatives in `x` and
`t` to a fixed small accuracy by a symbol: … split into half sum and half difference, divide by the
powers of `Ω` and truncate Fourier series in `k`". Here the truncation is a finite-rank linear map
built from point values (a partition of unity on the torus followed by Stone–Weierstrass for the
real trigonometric polynomials): it commutes with `∂_t,∂_x`, so the coefficients are as regular in
`(t,x)` as `g` itself.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Metric PacketTopology
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real ContDiff

/-- `cos` and `sin` of one torus coordinate. -/
def cw (a : WaveCircle) : ℝ := (fourier 1 a).re
def sw (a : WaveCircle) : ℝ := (fourier 1 a).im

theorem cw_cont : Continuous cw := Complex.continuous_re.comp (fourier 1).continuous
theorem sw_cont : Continuous sw := Complex.continuous_im.comp (fourier 1).continuous

theorem fourier_neg1 (a : WaveCircle) : fourier 1 (-a)=(starRingEnd ℂ) (fourier 1 a) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [← QuotientAddGroup.mk_neg,fourier_coe_apply,fourier_coe_apply,← Complex.exp_conj]
  congr 1; push_cast; simp [map_mul,map_div₀]
  have : (starRingEnd ℂ) 2=2 := Complex.conj_ofNat 2
  rw [this]

theorem cw_neg (a : WaveCircle) : cw (-a)=cw a := by simp only [cw,fourier_neg1,Complex.conj_re]
theorem sw_neg (a : WaveCircle) : sw (-a)=-sw a := by simp only [sw,fourier_neg1,Complex.conj_im]

def gc1 : C(SlabWave,ℝ) := ⟨fun k => cw k.1,cw_cont.comp continuous_fst⟩
def gs1 : C(SlabWave,ℝ) := ⟨fun k => sw k.1,sw_cont.comp continuous_fst⟩
def gc2 : C(SlabWave,ℝ) := ⟨fun k => cw k.2.1,cw_cont.comp continuous_snd.fst⟩
def gs2 : C(SlabWave,ℝ) := ⟨fun k => sw k.2.1,sw_cont.comp continuous_snd.fst⟩
def gc3 : C(SlabWave,ℝ) := ⟨fun k => cw k.2.2,cw_cont.comp continuous_snd.snd⟩
def gs3 : C(SlabWave,ℝ) := ⟨fun k => sw k.2.2,sw_cont.comp continuous_snd.snd⟩

/-- The six generators: `cos,sin` of the three coordinates. -/
def trigGen : Set C(SlabWave,ℝ) := {gc1,gs1,gc2,gs2,gc3,gs3}

/-- The real trigonometric polynomials on the torus. -/
def trigAlg : Subalgebra ℝ C(SlabWave,ℝ) := Algebra.adjoin ℝ trigGen

theorem gen_mem {g : C(SlabWave,ℝ)} (h : g ∈ trigGen) : g ∈ trigAlg := Algebra.subset_adjoin h

theorem circle_sep {a b : WaveCircle} (h : a ≠ b) : cw a ≠ cw b ∨ sw a ≠ sw b := by
  by_contra hc
  push Not at hc
  apply h
  have e : fourier 1 a=fourier 1 b := Complex.ext hc.1 hc.2
  rw [fourier_one,fourier_one] at e
  exact AddCircle.injective_toCircle (by positivity) (Subtype.ext e)

theorem trigAlg_sep : trigAlg.SeparatesPoints := by
  intro x y hxy
  have pick : ∀ g : C(SlabWave,ℝ),g ∈ trigGen → g x ≠ g y →
      ∃ f ∈ (fun f : C(SlabWave,ℝ) => (f : SlabWave → ℝ)) '' (trigAlg : Set C(SlabWave,ℝ)),f x ≠ f y :=
    fun g hg hne => ⟨g,⟨g,gen_mem hg,rfl⟩,hne⟩
  by_cases h1 : x.1=y.1
  · by_cases h2 : x.2.1=y.2.1
    · have h3 : x.2.2 ≠ y.2.2 := fun h => hxy (Prod.ext h1 (Prod.ext h2 h))
      rcases circle_sep h3 with h | h
      · exact pick gc3 (by simp [trigGen]) h
      · exact pick gs3 (by simp [trigGen]) h
    · rcases circle_sep h2 with h | h
      · exact pick gc2 (by simp [trigGen]) h
      · exact pick gs2 (by simp [trigGen]) h
  · rcases circle_sep h1 with h | h
    · exact pick gc1 (by simp [trigGen]) h
    · exact pick gs1 (by simp [trigGen]) h

/-- `T ↦ T(-·)`. -/
def negHom : C(SlabWave,ℝ) →ₐ[ℝ] C(SlabWave,ℝ) :=
  ContinuousMap.compRightAlgHom ℝ ℝ ⟨Neg.neg,continuous_neg⟩

theorem negHom_apply (T : C(SlabWave,ℝ)) (k : SlabWave) : negHom T k=T (-k) := rfl

theorem trigAlg_neg {T : C(SlabWave,ℝ)} (h : T ∈ trigAlg) : negHom T ∈ trigAlg := by
  have : trigAlg ≤ trigAlg.comap negHom := by
    refine Algebra.adjoin_le fun g hg => ?_
    simp only [trigGen,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    show negHom g ∈ trigAlg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · convert gen_mem (show gc1 ∈ trigGen by simp [trigGen]) using 1
      ext k; simp [negHom_apply,gc1,cw_neg]
    · convert trigAlg.neg_mem (gen_mem (show gs1 ∈ trigGen by simp [trigGen])) using 1
      ext k; simp [negHom_apply,gs1,sw_neg]
    · convert gen_mem (show gc2 ∈ trigGen by simp [trigGen]) using 1
      ext k; simp [negHom_apply,gc2,cw_neg]
    · convert trigAlg.neg_mem (gen_mem (show gs2 ∈ trigGen by simp [trigGen])) using 1
      ext k; simp [negHom_apply,gs2,sw_neg]
    · convert gen_mem (show gc3 ∈ trigGen by simp [trigGen]) using 1
      ext k; simp [negHom_apply,gc3,cw_neg]
    · convert trigAlg.neg_mem (gen_mem (show gs3 ∈ trigGen by simp [trigGen])) using 1
      ext k; simp [negHom_apply,gs3,sw_neg]
  exact this h

/-- `Ω(k)^2` as a continuous function. -/
def omC (ν : ℝ) : C(SlabWave,ℝ) :=
  ⟨fun k => bareFrequency ν (0,k)^2,((dispersion_cont ν).comp (continuous_const.prodMk continuous_id)).pow 2⟩

theorem omC_mem {ν : ℝ} (p : 0<ν) : omC ν ∈ trigAlg := by
  have e : omC ν=algebraMap ℝ C(SlabWave,ℝ) (ν^2+6)-(2:ℝ)•gc1-(2:ℝ)•gc2-(2:ℝ)•gc3 := by
    ext k
    simp [omC,gc1,gc2,gc3]
    rw [bare_frequency_square p]
    simp only [limitingNormalMass,cw]
    ring
  rw [e]
  have m1 := gen_mem (show gc1 ∈ trigGen by simp [trigGen])
  have m2 := gen_mem (show gc2 ∈ trigGen by simp [trigGen])
  have m3 := gen_mem (show gc3 ∈ trigGen by simp [trigGen])
  exact trigAlg.sub_mem (trigAlg.sub_mem (trigAlg.sub_mem (trigAlg.algebraMap_mem _)
    (trigAlg.smul_mem m1 2)) (trigAlg.smul_mem m2 2)) (trigAlg.smul_mem m3 2)

theorem omC_pow_mem {ν : ℝ} (p : 0<ν) (h : ℕ) : omC ν^h ∈ trigAlg := trigAlg.pow_mem (omC_mem p) h

/-- **The finite-rank approximation by point values**: a partition of unity at scale `δ`, each piece
replaced by a trigonometric polynomial within `η`. -/
theorem pou_approx {δ : ℝ} (hδ : 0<δ) : ∃ S : Finset SlabWave,∀ η>0,
    ∃ T : SlabWave → C(SlabWave,ℝ),(∀ s,T s ∈ trigAlg) ∧
      ∀ (u : SlabWave → ℝ) (M ε : ℝ),(∀ k,|u k| ≤ M) → (∀ k k',dist k k' < δ → |u k-u k'| ≤ ε) →
        ∀ k,|∑ s ∈ S,u s*T s k-u k| ≤ ε+S.card*M*η := by
  obtain ⟨t,-,ht,hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X:=SlabWave)) (half_pos hδ)
  set S := ht.toFinset
  let r : SlabWave → SlabWave → ℝ := fun s k => max 0 (δ-dist k s)
  have rc : ∀ s,Continuous (r s) := fun s => continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have r0 : ∀ s k,0 ≤ r s k := fun s k => le_max_left _ _
  have rpos : ∀ k,δ/2 ≤ ∑ s ∈ S,r s k := by
    intro k
    obtain ⟨s,hs,hk⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ k))
    have hsS : s ∈ S := ht.mem_toFinset.mpr hs
    have : δ/2 ≤ r s k := le_max_of_le_right (by rw [mem_ball] at hk; linarith)
    exact this.trans (Finset.single_le_sum (fun s _ => r0 s k) hsS)
  have hsum : ∀ k,0<∑ s ∈ S,r s k := fun k => (half_pos hδ).trans_le (rpos k)
  let φ : SlabWave → C(SlabWave,ℝ) := fun s => ⟨fun k => r s k/∑ s' ∈ S,r s' k,
    (rc s).div (continuous_finset_sum _ fun s' _ => rc s') fun k => (hsum k).ne'⟩
  refine ⟨S,fun η hη => ?_⟩
  have hT : ∀ s,∃ T : trigAlg,∀ k,‖(T : C(SlabWave,ℝ)) k-φ s k‖<η := fun s =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints trigAlg trigAlg_sep
      (φ s) (φ s).continuous η hη
  choose T' hTe using hT
  set T : SlabWave → C(SlabWave,ℝ) := fun s => (T' s : C(SlabWave,ℝ))
  have hTm : ∀ s,T s ∈ trigAlg := fun s => (T' s).2
  refine ⟨T,hTm,fun u M ε hM hε k => ?_⟩
  have hφ1 : ∑ s ∈ S,φ s k=1 := by
    simp only [φ,ContinuousMap.coe_mk,← Finset.sum_div]
    exact div_self (hsum k).ne'
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM k)
  have e : ∑ s ∈ S,u s*T s k-u k=∑ s ∈ S,u s*(T s k-φ s k)+∑ s ∈ S,φ s k*(u s-u k) := by
    calc ∑ s ∈ S,u s*T s k-u k=∑ s ∈ S,u s*T s k-(∑ s ∈ S,φ s k)*u k := by rw [hφ1,one_mul]
      _=∑ s ∈ S,(u s*(T s k-φ s k)+φ s k*(u s-u k)) := by
          rw [Finset.sum_mul,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
      _=_ := Finset.sum_add_distrib
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (add_comm _ _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ S,|u s*(T s k-φ s k)| ≤ ∑ s ∈ S,M*η := Finset.sum_le_sum fun s _ => by
          rw [abs_mul]
          have := hTe s k; rw [Real.norm_eq_abs] at this
          exact mul_le_mul (hM s) this.le (abs_nonneg _) M0
      _=S.card*M*η := by rw [Finset.sum_const,nsmul_eq_mul]; ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ S,|φ s k*(u s-u k)| ≤ ∑ s ∈ S,φ s k*ε := Finset.sum_le_sum fun s _ => by
          have p0 : 0 ≤ φ s k := div_nonneg (r0 s k) (hsum k).le
          rw [abs_mul,abs_of_nonneg p0]
          by_cases hd : dist k s<δ
          · exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hε k s hd) p0
          · have : r s k=0 := max_eq_left (by linarith [not_lt.mp hd])
            have : φ s k=0 := by simp only [φ,ContinuousMap.coe_mk,this,zero_div]
            rw [this]; simp
      _=ε := by rw [← Finset.sum_mul,hφ1,one_mul]

/-- `Ω(k)`. -/
abbrev Om (ν : ℝ) (k : SlabWave) : ℝ := bareFrequency ν (0,k)

theorem Om_sq_le {ν : ℝ} (p : 0<ν) (k : SlabWave) : Om ν k^2 ≤ ν^2+12 := by
  have a (x : WaveCircle) : -1 ≤ (fourier 1 x).re := by
    have := (Complex.abs_re_le_norm (fourier 1 x)).trans_eq (Circle.norm_coe _)
    linarith [neg_abs_le (fourier 1 x).re]
  show bareFrequency ν (0,k)^2 ≤ _
  rw [bare_frequency_square p]
  simp only [limitingNormalMass]
  linarith [a k.1,a k.2.1,a k.2.2]

theorem Om_le {ν : ℝ} (p : 0<ν) (k : SlabWave) : Om ν k ≤ ν^2+13 := by
  nlinarith [Om_sq_le p k,sq_nonneg (Om ν k-1)]

theorem Om_pos {ν : ℝ} (p : 0<ν) (k : SlabWave) : 0<Om ν k := bare_frequency_pos p _

theorem Om_neg (ν : ℝ) (k : SlabWave) : Om ν (-k)=Om ν k := by
  simp only [Om,bareFrequency,limitingNormalMass,Prod.snd_neg,Prod.fst_neg,fourier_neg1,Complex.conj_re]

theorem Om_cont (ν : ℝ) : Continuous (Om ν) :=
  (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)

/-- The even part divided by `Ω²` and the odd part divided by `Ω`. -/
def uE (ν : ℝ) (u : SlabWave → ℝ) (k : SlabWave) : ℝ := (u k+u (-k))/(2*Om ν k^2)
def uO (ν : ℝ) (u : SlabWave → ℝ) (k : SlabWave) : ℝ := (u k-u (-k))/(2*Om ν k)

/-- **The symbol approximation** of `u`: the half sum divided by `Ω²` and the half difference divided
by `Ω`, each replaced by the finite-rank approximation, made even resp. odd in `k`. -/
def symb (ν : ℝ) (S : Finset SlabWave) (T : SlabWave → C(SlabWave,ℝ)) (u : SlabWave → ℝ) (k : SlabWave) : ℝ :=
  ∑ s ∈ S,(uE ν u s*(Om ν k^2*((T s k+T s (-k))/2))+uO ν u s*(Om ν k*((T s k-T s (-k))/2)))

theorem symb_err {ν : ℝ} (p : 0<ν) {S : Finset SlabWave} {T : SlabWave → C(SlabWave,ℝ)} {δ η : ℝ}
    (hA : ∀ (u : SlabWave → ℝ) (M ε : ℝ),(∀ k,|u k| ≤ M) → (∀ k k',dist k k' < δ → |u k-u k'| ≤ ε) →
        ∀ k,|∑ s ∈ S,u s*T s k-u k| ≤ ε+S.card*M*η)
    (u : SlabWave → ℝ) {M ε : ℝ} (hM : ∀ k,|uE ν u k| ≤ M ∧ |uO ν u k| ≤ M)
    (hε : ∀ k k',dist k k' < δ → |uE ν u k-uE ν u k'| ≤ ε ∧ |uO ν u k-uO ν u k'| ≤ ε) (k : SlabWave) :
    |symb ν S T u k-u k| ≤ (2*ν^2+25)*(ε+S.card*M*η) := by
  set ue := uE ν u; set uo := uO ν u
  set Ae : SlabWave → ℝ := fun k => ∑ s ∈ S,ue s*T s k
  set Ao : SlabWave → ℝ := fun k => ∑ s ∈ S,uo s*T s k
  have hO := Om_pos p k
  have hsymb : symb ν S T u k=Om ν k^2*((Ae k+Ae (-k))/2)+Om ν k*((Ao k-Ao (-k))/2) := by
    simp only [symb,Ae,Ao,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hu : u k=Om ν k^2*ue k+Om ν k*uo k := by
    simp only [ue,uo,uE,uO]; field_simp; ring
  have hue : ue (-k)=ue k := by simp only [ue,uE,neg_neg,Om_neg]; ring
  have huo : uo (-k)=-uo k := by simp only [uo,uO,neg_neg,Om_neg]; ring
  have e1 := hA ue M ε (fun k => (hM k).1) (fun k k' h => (hε k k' h).1)
  have e2 := hA uo M ε (fun k => (hM k).2) (fun k k' h => (hε k k' h).2)
  set er := ε+S.card*M*η
  have q1 := e1 k; have q2 := e1 (-k); have q3 := e2 k; have q4 := e2 (-k)
  rw [hue] at q2; rw [huo] at q4
  have ee : symb ν S T u k-u k=Om ν k^2*(((Ae k-ue k)+(Ae (-k)-ue k))/2)+
      Om ν k*(((Ao k-uo k)-(Ao (-k)-(-uo k)))/2) := by rw [hsymb,hu]; ring
  rw [ee]
  have b1 : |((Ae k-ue k)+(Ae (-k)-ue k))/2| ≤ er := by
    rw [abs_div,abs_two]; linarith [abs_add_le (Ae k-ue k) (Ae (-k)-ue k)]
  have b2 : |((Ao k-uo k)-(Ao (-k)-(-uo k)))/2| ≤ er := by
    rw [abs_div,abs_two]; linarith [abs_sub (Ao k-uo k) (Ao (-k)-(-uo k))]
  have s1 := Om_sq_le p k; have s2 := Om_le p k
  calc _ ≤ |Om ν k^2*(((Ae k-ue k)+(Ae (-k)-ue k))/2)|+|Om ν k*(((Ao k-uo k)-(Ao (-k)-(-uo k)))/2)| :=
        abs_add_le _ _
    _ ≤ (ν^2+12)*er+(ν^2+13)*er := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos hO]
        exact add_le_add (mul_le_mul s1 b1 (abs_nonneg _) (by positivity))
          (mul_le_mul s2 b2 (abs_nonneg _) (by positivity))
    _=_ := by ring

/-- A uniform bound and a uniform modulus in `k` over a compact set of `(t,x)`. -/
theorem mod_bound {G : (ℝ × ℝ) × SlabWave → ℝ} (hG : Continuous G) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    {ε : ℝ} (hε : 0<ε) : ∃ δ>0,∃ M,∀ q ∈ Q,∀ k,|G (q,k)| ≤ M ∧ ∀ k',dist k k' < δ → |G (q,k)-G (q,k')| ≤ ε := by
  have hc : IsCompact (Q ×ˢ (univ : Set SlabWave)) := hQ.prod isCompact_univ
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hG.continuousOn) ε hε
  refine ⟨δ,hδ,M,fun q hq k => ⟨?_,fun k' hk => ?_⟩⟩
  · have := hM (q,k) ⟨hq,mem_univ _⟩; rwa [Real.norm_eq_abs] at this
  · have hd : dist (q,k) (q,k') < δ := by
      rw [Prod.dist_eq,dist_self]; simpa using hk
    have := h (q,k) ⟨hq,mem_univ _⟩ (q,k') ⟨hq,mem_univ _⟩ hd
    rw [Real.dist_eq] at this; exact this.le

/-- The data of [symb_err] for a continuous family `F(q,·)`, `q∈Q`. -/
theorem symb_data {ν : ℝ} (p : 0<ν) {F : (ℝ × ℝ) × SlabWave → ℝ} (hF : Continuous F) {Q : Set (ℝ × ℝ)}
    (hQ : IsCompact Q) {ε : ℝ} (hε : 0<ε) : ∃ δ>0,∃ M,∀ q ∈ Q,
      (∀ k,|uE ν (fun k => F (q,k)) k| ≤ M ∧ |uO ν (fun k => F (q,k)) k| ≤ M) ∧
      ∀ k k',dist k k' < δ → |uE ν (fun k => F (q,k)) k-uE ν (fun k => F (q,k)) k'| ≤ ε ∧
        |uO ν (fun k => F (q,k)) k-uO ν (fun k => F (q,k)) k'| ≤ ε := by
  have cn : Continuous fun z : (ℝ × ℝ) × SlabWave => F (z.1,-z.2) :=
    hF.comp (continuous_fst.prodMk continuous_snd.neg)
  have cO : Continuous fun z : (ℝ × ℝ) × SlabWave => Om ν z.2 := (Om_cont ν).comp continuous_snd
  have hE : Continuous fun z : (ℝ × ℝ) × SlabWave => (F z+F (z.1,-z.2))/(2*Om ν z.2^2) :=
    (hF.add cn).div (continuous_const.mul (cO.pow 2)) fun z => by have := Om_pos p z.2; positivity
  have hO : Continuous fun z : (ℝ × ℝ) × SlabWave => (F z-F (z.1,-z.2))/(2*Om ν z.2) :=
    (hF.sub cn).div (continuous_const.mul cO) fun z => by have := Om_pos p z.2; positivity
  obtain ⟨δ1,hδ1,M1,h1⟩ := mod_bound hE hQ hε
  obtain ⟨δ2,hδ2,M2,h2⟩ := mod_bound hO hQ hε
  refine ⟨min δ1 δ2,lt_min hδ1 hδ2,max M1 M2,fun q hq => ⟨fun k => ⟨?_,?_⟩,fun k k' hk => ⟨?_,?_⟩⟩⟩
  · exact (h1 q hq k).1.trans (le_max_left _ _)
  · exact (h2 q hq k).1.trans (le_max_right _ _)
  · exact (h1 q hq k).2 k' (hk.trans_le (min_le_left _ _))
  · exact (h2 q hq k).2 k' (hk.trans_le (min_le_right _ _))

/-! ### The access profile: its derivatives and its continuity in `(t,x,v)` -/

/-- `∂_t g`. -/
def accGt (D : ℝ) (ψ : ℝ → ℝ) (v t x : ℝ) : ℝ :=
  (Real.exp (D*x)*ψ v+Real.exp (D*(1-x))*ψ (-v))*deriv Real.smoothTransition (t-flight v x)

/-- `∂_x g`, using `∂_x(t-d(x))=1/v`. -/
def accGx (D : ℝ) (ψ : ℝ → ℝ) (v t x : ℝ) : ℝ :=
  (D*Real.exp (D*x)*ψ v-D*Real.exp (D*(1-x))*ψ (-v))*Real.smoothTransition (t-flight v x)+
    (Real.exp (D*x)*ψ v+Real.exp (D*(1-x))*ψ (-v))*(deriv Real.smoothTransition (t-flight v x)*(1/v))

theorem flight_hasDeriv (v t x : ℝ) : HasDerivAt (fun y => t-flight v y) (1/v) x := by
  by_cases h : 0<v
  · have e : (fun y => t-flight v y)=fun y => t-(1-y)/v := funext fun y => by simp [flight,h]
    rw [e]
    have := (((hasDerivAt_id x).const_sub 1).div_const v).const_sub t
    convert this using 1; field_simp
  · have e : (fun y => t-flight v y)=fun y => t-(-y/v) := funext fun y => by simp [flight,h]
    rw [e]
    have := ((hasDerivAt_id x).neg.div_const v).const_sub t
    convert this using 1; field_simp

theorem smoothT_hasDeriv (u : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
  ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) u).hasDerivAt

theorem smoothT_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl

theorem accG_hasDeriv_t (D : ℝ) (ψ : ℝ → ℝ) (v t x : ℝ) :
    HasDerivAt (fun s => accG D ψ v s x) (accGt D ψ v t x) t := by
  have := ((smoothT_hasDeriv (t-flight v x)).comp t ((hasDerivAt_id t).sub_const (flight v x))).const_mul
    (Real.exp (D*x)*ψ v+Real.exp (D*(1-x))*ψ (-v))
  simp only [accG,gProf,accGt]
  convert this using 1; simp

theorem accG_hasDeriv_x (D : ℝ) (ψ : ℝ → ℝ) (v t x : ℝ) :
    HasDerivAt (fun y => accG D ψ v t y) (accGx D ψ v t x) x := by
  have h1 : HasDerivAt (fun y => Real.exp (D*y)*ψ v+Real.exp (D*(1-y))*ψ (-v))
      (D*Real.exp (D*x)*ψ v-D*Real.exp (D*(1-x))*ψ (-v)) x := by
    have a := (((hasDerivAt_id x).const_mul D).exp).mul_const (ψ v)
    have b := ((((hasDerivAt_id x).const_sub 1).const_mul D).exp).mul_const (ψ (-v))
    convert a.add b using 1; simp; ring
  have h2 := (smoothT_hasDeriv (t-flight v x)).comp x (flight_hasDeriv v t x)
  simp only [accG,gProf,accGx]
  convert h1.mul h2 using 1

/-- A function given by a flight-time expression is continuous in `(t,x,v)` when its amplitudes
vanish for `|v|<v_*`. -/
theorem flight_comb_cont {vs : ℝ} (hvs : 0<vs) {A1 A2 : (ℝ × ℝ) × ℝ → ℝ} (c1 : Continuous A1)
    (c2 : Continuous A2) (z1 : ∀ z : (ℝ × ℝ) × ℝ,|z.2|<vs → A1 z=0) (z2 : ∀ z : (ℝ × ℝ) × ℝ,|z.2|<vs → A2 z=0)
    {L1 L2 : ℝ → ℝ} (l1 : Continuous L1) (l2 : Continuous L2) :
    Continuous fun z : (ℝ × ℝ) × ℝ => A1 z*L1 (z.1.1-flight z.2 z.1.2)+
      A2 z*(L2 (z.1.1-flight z.2 z.1.2)*(1/z.2)) := by
  set Φ := fun z : (ℝ × ℝ) × ℝ => A1 z*L1 (z.1.1-flight z.2 z.1.2)+A2 z*(L2 (z.1.1-flight z.2 z.1.2)*(1/z.2))
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases lt_trichotomy z.2 0 with h | h | h
  · set Φm := fun z : (ℝ × ℝ) × ℝ => A1 z*L1 (z.1.1-(-z.1.2/z.2))+A2 z*(L2 (z.1.1-(-z.1.2/z.2))*(1/z.2))
    have U : IsOpen {w : (ℝ × ℝ) × ℝ | w.2<0} := isOpen_lt continuous_snd continuous_const
    have cd : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => -w.1.2/w.2) {w | w.2<0} :=
      (continuous_snd.comp continuous_fst).neg.continuousOn.div continuous_snd.continuousOn
        fun w hw => ne_of_lt hw
    have ci : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => 1/w.2) {w | w.2<0} :=
      continuousOn_const.div continuous_snd.continuousOn fun w hw => ne_of_lt hw
    have cm : ContinuousOn Φm {w | w.2<0} := by
      have ct : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => w.1.1-(-w.1.2/w.2)) {w | w.2<0} :=
        (continuous_fst.comp continuous_fst).continuousOn.sub cd
      exact (c1.continuousOn.mul (l1.comp_continuousOn ct)).add
        (c2.continuousOn.mul ((l2.comp_continuousOn ct).mul ci))
    refine (cm.continuousAt (U.mem_nhds h)).congr ?_
    filter_upwards [U.mem_nhds h] with w hw
    simp only [Φm,Φ,flight,if_neg (not_lt.mpr (le_of_lt (show w.2<0 from hw)))]
  · have U : IsOpen {w : (ℝ × ℝ) × ℝ | |w.2|<vs} := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hz : z ∈ {w : (ℝ × ℝ) × ℝ | |w.2|<vs} := by simp [h,hvs]
    refine (continuousAt_const (y:=(0:ℝ))).congr ?_
    filter_upwards [U.mem_nhds hz] with w hw
    simp only [Φ,z1 w hw,z2 w hw,zero_mul,add_zero]
  · set Φp := fun z : (ℝ × ℝ) × ℝ => A1 z*L1 (z.1.1-(1-z.1.2)/z.2)+A2 z*(L2 (z.1.1-(1-z.1.2)/z.2)*(1/z.2))
    have U : IsOpen {w : (ℝ × ℝ) × ℝ | 0<w.2} := isOpen_lt continuous_const continuous_snd
    have cd : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => (1-w.1.2)/w.2) {w | 0<w.2} :=
      (continuous_const.sub (continuous_snd.comp continuous_fst)).continuousOn.div continuous_snd.continuousOn
        fun w hw => ne_of_gt hw
    have ci : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => 1/w.2) {w | 0<w.2} :=
      continuousOn_const.div continuous_snd.continuousOn fun w hw => ne_of_gt hw
    have cp : ContinuousOn Φp {w | 0<w.2} := by
      have ct : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => w.1.1-(1-w.1.2)/w.2) {w | 0<w.2} :=
        (continuous_fst.comp continuous_fst).continuousOn.sub cd
      exact (c1.continuousOn.mul (l1.comp_continuousOn ct)).add
        (c2.continuousOn.mul ((l2.comp_continuousOn ct).mul ci))
    refine (cp.continuousAt (U.mem_nhds h)).congr ?_
    filter_upwards [U.mem_nhds h] with w hw
    simp only [Φp,Φ,flight,if_pos (show 0<w.2 from hw)]

section access
variable {D vs : ℝ} (hvs : 0<vs) {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψs : ∀ u ≤ vs,ψ u=0)
include hvs cψ hψs

theorem amp_zero (z : (ℝ × ℝ) × ℝ) (hz : |z.2|<vs) : ψ z.2=0 ∧ ψ (-z.2)=0 :=
  ⟨hψs _ ((le_abs_self _).trans hz.le),hψs _ ((neg_le_abs _).trans hz.le)⟩

theorem accG_cont3 : Continuous fun z : (ℝ × ℝ) × ℝ => accG D ψ z.2 z.1.1 z.1.2 := by
  have := flight_comb_cont hvs (A1:=fun z => Real.exp (D*z.1.2)*ψ z.2+Real.exp (D*(1-z.1.2))*ψ (-z.2))
    (A2:=fun _ => 0) (by fun_prop) continuous_const
    (fun z hz => by simp [(amp_zero hvs cψ hψs z hz).1,(amp_zero hvs cψ hψs z hz).2]) (fun _ _ => rfl)
    Real.smoothTransition.continuous continuous_const (L2:=fun _ => 0)
  simpa [accG,gProf] using this

theorem accGt_cont3 : Continuous fun z : (ℝ × ℝ) × ℝ => accGt D ψ z.2 z.1.1 z.1.2 := by
  have := flight_comb_cont hvs (A1:=fun z => Real.exp (D*z.1.2)*ψ z.2+Real.exp (D*(1-z.1.2))*ψ (-z.2))
    (A2:=fun _ => 0) (by fun_prop) continuous_const
    (fun z hz => by simp [(amp_zero hvs cψ hψs z hz).1,(amp_zero hvs cψ hψs z hz).2]) (fun _ _ => rfl)
    smoothT_deriv_cont continuous_const (L2:=fun _ => 0)
  simpa [accGt] using this

theorem accGx_cont3 : Continuous fun z : (ℝ × ℝ) × ℝ => accGx D ψ z.2 z.1.1 z.1.2 := by
  have := flight_comb_cont hvs (A1:=fun z => D*Real.exp (D*z.1.2)*ψ z.2-D*Real.exp (D*(1-z.1.2))*ψ (-z.2))
    (A2:=fun z => Real.exp (D*z.1.2)*ψ z.2+Real.exp (D*(1-z.1.2))*ψ (-z.2)) (by fun_prop) (by fun_prop)
    (fun z hz => by simp [(amp_zero hvs cψ hψs z hz).1,(amp_zero hvs cψ hψs z hz).2])
    (fun z hz => by simp [(amp_zero hvs cψ hψs z hz).1,(amp_zero hvs cψ hψs z hz).2])
    Real.smoothTransition.continuous smoothT_deriv_cont
  simpa [accGx] using this

end access

/-- For fixed `v`, `g` is smooth in `(t,x)`. -/
theorem accG_smooth (D : ℝ) (ψ : ℝ → ℝ) (v : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => accG D ψ v q.1 q.2 := by
  have hH : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  by_cases h : 0<v
  · have e : (fun q : ℝ × ℝ => accG D ψ v q.1 q.2)=fun q => (Real.exp (D*q.2)*ψ v+Real.exp (D*(1-q.2))*ψ (-v))*
        Real.smoothTransition (q.1-(1-q.2)/v) := funext fun q => by simp [accG,gProf,flight,h]
    rw [e]
    exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp (D*q.2)*ψ v+Real.exp (D*(1-q.2))*ψ (-v)).mul
      (hH.comp (by fun_prop))
  · have e : (fun q : ℝ × ℝ => accG D ψ v q.1 q.2)=fun q => (Real.exp (D*q.2)*ψ v+Real.exp (D*(1-q.2))*ψ (-v))*
        Real.smoothTransition (q.1-(-q.2/v)) := funext fun q => by simp [accG,gProf,flight,h]
    rw [e]
    exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp (D*q.2)*ψ v+Real.exp (D*(1-q.2))*ψ (-v)).mul
      (hH.comp (by fun_prop))

/-! ### Symbols and the symbolized weight -/

/-- Continuous, and smooth on each of the closed pieces `t≤T_1`, `t≥T_1`. -/
def PieceSmooth (T1 : ℝ) (c : ℝ × ℝ → ℝ) : Prop :=
  Continuous c ∧ ContDiffOn ℝ ∞ c {q | q.1 ≤ T1} ∧ ContDiffOn ℝ ∞ c {q | T1 ≤ q.1}

/-- **A symbol** (eq:dir-symbol), on unsigned waves: `b(t,x,k)=Ω(k)^2E+Ω(k)O`, a finite sum of products
of functions of `(t,x)` (piecewise smooth with the corner `T_1`) with real trigonometric polynomials in
`k`, even for `E`, odd for `O`. -/
def IsSymbol (ν T1 : ℝ) (b : ℝ → ℝ → SlabWave → ℝ) : Prop :=
  ∃ (ι : Type) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (E O : ι → C(SlabWave,ℝ)),
    (∀ i,E i ∈ trigAlg ∧ O i ∈ trigAlg ∧ (∀ k,E i (-k)=E i k) ∧ ∀ k,O i (-k)=-O i k) ∧
    (∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) ∧
    ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*E i k)+d i (t,x)*(Om ν k*O i k))

theorem symb_hasDeriv (ν : ℝ) (S : Finset SlabWave) (T : SlabWave → C(SlabWave,ℝ)) {u : ℝ → SlabWave → ℝ}
    {u' : SlabWave → ℝ} {t0 : ℝ} (h : ∀ k,HasDerivAt (fun t => u t k) (u' k) t0) (k : SlabWave) :
    HasDerivAt (fun t => symb ν S T (u t) k) (symb ν S T u' k) t0 := by
  simp only [symb,uE,uO]
  exact HasDerivAt.fun_sum fun s _ => (((h s).add (h (-s))).div_const _).mul_const _ |>.add
    ((((h s).sub (h (-s))).div_const _).mul_const _)

theorem symb_cont (ν : ℝ) (S : Finset SlabWave) (T : SlabWave → C(SlabWave,ℝ)) (u : SlabWave → ℝ) :
    Continuous (symb ν S T u) := by
  unfold symb
  have cO := Om_cont ν
  refine continuous_finset_sum _ fun s _ => ?_
  have c1 := (T s).continuous; have c2 := (T s).continuous.comp continuous_neg
  exact (continuous_const.mul ((cO.pow 2).mul ((c1.add c2).div_const 2))).add
    (continuous_const.mul (cO.mul ((c1.sub c2).div_const 2)))

set_option maxHeartbeats 4000000 in
/-- **le:dir-strict** (directional.tex). On the slab return kernel, with the paper's velocity
`v_+=-∂_1Ω` and `λ` the `λ` of le:lambda: for every `h_b` there are `T_0`, the corner `T_1`, a symbol
`b` of class eq:dir-symbol, and thresholds `δ_1,τ_0`, such that for all `δ_b≤δ_1`, `τ≤τ_0` the weight
`a=1+τ(b+δ_bΩ^{2h_b})` of eq:dir-S satisfies `a(0)≥1+ξ_0`, `a(T_0)≤1-ξ_0` and
`-∂_ta+v∂_xa+2b_0{𝒥(a)-λa}≤-ξ_0` for `0<t<T_0`, `t≠T_1`, uniformly in `b_0∈[b_-,b_+]`, with
`ξ_0=κτ`. -/
theorem dir_strict_symbol {ν : ℝ} (p : 0<ν) {bm bp vs Ψ : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp) (hvs : 0<vs)
    {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    {b0 : SlabWave} (hb0 : 0<ψ (nvel ν b0)) (h : ℕ) :
    ∃ T0>0,∃ T1 ∈ Set.Ioo 0 T0,∃ b : ℝ → ℝ → SlabWave → ℝ,IsSymbol ν T1 b ∧
      ∃ δ1>0,∃ τ0>0,∃ κ>0,∀ δb ∈ Set.Ioc 0 δ1,∀ τ ∈ Set.Ioc 0 τ0,
        let a : ℝ → ℝ → SlabWave → ℝ := fun t x k => 1+τ*(b t x k+δb*Om ν k^(2*h))
        (∀ x k,Continuous fun t => a t x k) ∧
        (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+κ*τ ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-κ*τ) ∧
        ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
          HasDerivAt (fun y => a t y k) dx x ∧ ∀ b' ∈ Set.Icc bm bp,
            -dt+(-nvel ν k)*dx+2*b'*(retJ (retKernel p) (a t x) k-loss208 ν k*a t x k) ≤ -(κ*τ) := by
  set v : SlabWave → ℝ := fun k => -nvel ν k
  have cv : Continuous v := (nvel_cont p).neg
  obtain ⟨V,hV⟩ : ∃ V,∀ k,|v k| ≤ V := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cv.continuousOn
    exact ⟨C,fun k => by simpa [Real.norm_eq_abs] using hC k (mem_univ k)⟩
  obtain ⟨lp,hlp⟩ := retKernel_mass_bound p
  obtain ⟨c,hc,hlow⟩ := retKernel_access p cψ hψ0 hb0
  have hlow' : ∀ k,c ≤ retJl (retKernel p) (fun k => ψ (v k)+ψ (-v k)) k := by
    intro k
    have e : (fun k => ψ (v k)+ψ (-v k))=fun k => ψ (nvel ν k)+ψ (-nvel ν k) :=
      funext fun k => by simp only [v,neg_neg]; ring
    rw [e]; exact hlow k
  obtain ⟨T0,hT0,T1,hT1,D,f,f',fc,fs1,fs2,fd,⟨F',hF'⟩,ε0,hε0,τ0,hτ0,κ,hκ,main⟩ :=
    dir_strict_kernel_perturb (retKernel p) v cv.measurable hbm hbmp hvs hV hlp ψ cψ.measurable hψ0 hψs hψb
      (access_of_lower (retKernel p) v cv.measurable ψ cψ.measurable hψ0 hψb hc hlow')
  obtain ⟨Fm,hFm⟩ : ∃ Fm,∀ t ∈ Set.Icc 0 T0,|f t| ≤ Fm := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=T0)).exists_bound_of_continuousOn fc.continuousOn
    exact ⟨C,fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
  -- the accuracy of the approximation
  set η' := ε0/(|Fm|+|F'|+1)
  have hη' : 0<η' := by positivity
  set W := 2*ν^2+25
  have hW : 0<W := by positivity
  set ε' := η'/(2*W)
  have hε' : 0<ε' := by positivity
  set Q : Set (ℝ × ℝ) := Set.Icc 0 T0 ×ˢ Set.Icc 0 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have cz : Continuous fun z : (ℝ × ℝ) × SlabWave => ((z.1.1,z.1.2),v z.2) :=
    (continuous_fst.prodMk (cv.comp continuous_snd))
  have cg : Continuous fun z : (ℝ × ℝ) × SlabWave => accG D ψ (v z.2) z.1.1 z.1.2 :=
    (accG_cont3 hvs cψ hψs).comp cz
  have cgt : Continuous fun z : (ℝ × ℝ) × SlabWave => accGt D ψ (v z.2) z.1.1 z.1.2 :=
    (accGt_cont3 hvs cψ hψs).comp cz
  have cgx : Continuous fun z : (ℝ × ℝ) × SlabWave => accGx D ψ (v z.2) z.1.1 z.1.2 :=
    (accGx_cont3 hvs cψ hψs).comp cz
  obtain ⟨δ1',hδ1',M1,d1⟩ := symb_data p (continuous_const : Continuous fun _ : (ℝ × ℝ) × SlabWave => (1:ℝ)) hQ hε'
  obtain ⟨δ2,hδ2,M2,d2⟩ := symb_data p cg hQ hε'
  obtain ⟨δ3,hδ3,M3,d3⟩ := symb_data p cgt hQ hε'
  obtain ⟨δ4,hδ4,M4,d4⟩ := symb_data p cgx hQ hε'
  set δ := min (min δ1' δ2) (min δ3 δ4)
  have hδ : 0<δ := lt_min (lt_min hδ1' hδ2) (lt_min hδ3 hδ4)
  set M := |M1|+|M2|+|M3|+|M4|
  have hM : 0 ≤ M := by positivity
  obtain ⟨S,hS⟩ := pou_approx hδ
  set η := ε'/(S.card*M+1)
  have hη : 0<η := by positivity
  obtain ⟨T,hTm,hA⟩ := hS η hη
  have key : ∀ (u : SlabWave → ℝ) (δu Mu : ℝ),δ ≤ δu → Mu ≤ M → (∀ k,|uE ν u k| ≤ Mu ∧ |uO ν u k| ≤ Mu) →
      (∀ k k',dist k k' < δu → |uE ν u k-uE ν u k'| ≤ ε' ∧ |uO ν u k-uO ν u k'| ≤ ε') →
      ∀ k,|symb ν S T u k-u k| ≤ η' := by
    intro u δu Mu hδu hMu hb hm k
    have := symb_err p hA u (M:=M) (ε:=ε') (fun k => ⟨(hb k).1.trans hMu,(hb k).2.trans hMu⟩)
      (fun k k' hk => hm k k' (hk.trans_le hδu)) k
    have hsm : (S.card:ℝ)*M*η ≤ ε' := by
      have : (S.card:ℝ)*M*η=ε'*((S.card*M)/(S.card*M+1)) := by simp only [η]; ring
      rw [this]
      exact mul_le_of_le_one_right hε'.le ((div_le_one (by positivity)).mpr (by linarith))
    calc _ ≤ W*(ε'+S.card*M*η) := this
      _ ≤ W*(2*ε') := mul_le_mul_of_nonneg_left (by linarith) hW.le
      _=η' := by simp only [ε']; field_simp
  have a1 := abs_nonneg M1; have a2 := abs_nonneg M2; have a3 := abs_nonneg M3; have a4 := abs_nonneg M4
  have hM1 : M1 ≤ M := by linarith [le_abs_self M1]
  have hM2 : M2 ≤ M := by linarith [le_abs_self M2]
  have hM3 : M3 ≤ M := by linarith [le_abs_self M3]
  have hM4 : M4 ≤ M := by linarith [le_abs_self M4]
  have hd1 : δ ≤ δ1' := (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hd4 : δ ≤ δ4 := (min_le_right _ _).trans (min_le_right _ _)
  have k1 : ∀ k,|symb ν S T (fun _ => 1) k-1| ≤ η' := by
    have q : ((0:ℝ),(0:ℝ)) ∈ Q := ⟨⟨le_rfl,hT0.le⟩,⟨le_rfl,zero_le_one⟩⟩
    exact key _ δ1' M1 hd1 hM1 (d1 _ q).1 (d1 _ q).2
  have kg : ∀ t x,0 ≤ t → t ≤ T0 → 0 ≤ x → x ≤ 1 → ∀ k,
      |symb ν S T (fun k => accG D ψ (v k) t x) k-accG D ψ (v k) t x| ≤ η' := fun t x h1 h2 h3 h4 =>
    key _ δ2 M2 hd2 hM2 (d2 (t,x) ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩).1 (d2 (t,x) ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩).2
  have kgt : ∀ t x,0 ≤ t → t ≤ T0 → 0 ≤ x → x ≤ 1 → ∀ k,
      |symb ν S T (fun k => accGt D ψ (v k) t x) k-accGt D ψ (v k) t x| ≤ η' := fun t x h1 h2 h3 h4 =>
    key _ δ3 M3 hd3 hM3 (d3 (t,x) ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩).1 (d3 (t,x) ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩).2
  have kgx : ∀ t x,0 ≤ t → t ≤ T0 → 0 ≤ x → x ≤ 1 → ∀ k,
      |symb ν S T (fun k => accGx D ψ (v k) t x) k-accGx D ψ (v k) t x| ≤ η' := fun t x h1 h2 h3 h4 =>
    key _ δ4 M4 hd4 hM4 (d4 (t,x) ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩).1 (d4 (t,x) ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩).2
  -- the symbol and the error
  set C1 : SlabWave → ℝ := symb ν S T (fun _ => 1)
  set sg : ℝ → ℝ → SlabWave → ℝ := fun t x => symb ν S T (fun k => accG D ψ (v k) t x)
  set b : ℝ → ℝ → SlabWave → ℝ := fun t x k => f t*C1 k-sg t x k
  set e : ℝ → ℝ → SlabWave → ℝ := fun t x k => f t*(C1 k-1)-(sg t x k-accG D ψ (v k) t x)
  have sgt : ∀ t x k,HasDerivAt (fun s => sg s x k) (symb ν S T (fun k => accGt D ψ (v k) t x) k) t :=
    fun t x k => symb_hasDeriv ν S T (fun k => accG_hasDeriv_t D ψ (v k) t x) k
  have sgx : ∀ t x k,HasDerivAt (fun y => sg t y k) (symb ν S T (fun k => accGx D ψ (v k) t x) k) x :=
    fun t x k => symb_hasDeriv ν S T (u:=fun y k => accG D ψ (v k) t y) (fun k => accG_hasDeriv_x D ψ (v k) t x) k
  have Fm0 : 0 ≤ |Fm| := abs_nonneg _
  have F'0 : 0 ≤ |F'| := abs_nonneg _
  have hη'ε : (|Fm|+|F'|+1)*η'=ε0 := by simp only [η']; field_simp
  refine ⟨T0,hT0,T1,hT1,b,?_,ε0/((ν^2+12)^h+1),by positivity,τ0,hτ0,κ,hκ,?_⟩
  · -- `b` is a symbol
    refine ⟨SlabWave,S,fun s q => f q.1*uE ν (fun _ => 1) s-(accG D ψ (v s) q.1 q.2+accG D ψ (v (-s)) q.1 q.2)/(2*Om ν s^2),
      fun s q => f q.1*uO ν (fun _ => 1) s-(accG D ψ (v s) q.1 q.2-accG D ψ (v (-s)) q.1 q.2)/(2*Om ν s),
      fun s => (1/2:ℝ)•(T s+negHom (T s)),fun s => (1/2:ℝ)•(T s-negHom (T s)),?_,?_,?_⟩
    · intro s
      refine ⟨trigAlg.smul_mem (trigAlg.add_mem (hTm s) (trigAlg_neg (hTm s))) _,
        trigAlg.smul_mem (trigAlg.sub_mem (hTm s) (trigAlg_neg (hTm s))) _,fun k => ?_,fun k => ?_⟩
      · simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,negHom_apply,neg_neg,smul_eq_mul]; ring
      · simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,negHom_apply,neg_neg,smul_eq_mul]; ring
    · intro s
      have sm1 := accG_smooth D ψ (v s); have sm2 := accG_smooth D ψ (v (-s))
      have pf : ∀ (α : ℝ) (G : ℝ × ℝ → ℝ),ContDiff ℝ ∞ G → PieceSmooth T1 fun q => f q.1*α-G q := by
        intro α G hG
        refine ⟨((fc.comp continuous_fst).mul continuous_const).sub hG.continuous,?_,?_⟩
        · exact ((fs1.comp contDiff_fst.contDiffOn fun q hq => hq).mul contDiffOn_const).sub hG.contDiffOn
        · exact ((fs2.comp contDiff_fst.contDiffOn fun q hq => hq).mul contDiffOn_const).sub hG.contDiffOn
      exact ⟨pf _ _ ((sm1.add sm2).div_const _),pf _ _ ((sm1.sub sm2).div_const _)⟩
    · intro t x k
      simp only [b,C1,sg,symb,uE,uO,Finset.mul_sum,← Finset.sum_sub_distrib,ContinuousMap.smul_apply,
        ContinuousMap.add_apply,ContinuousMap.sub_apply,negHom_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
  intro δb hδb τ hτ
  set w : SlabWave → ℝ := fun k => δb*Om ν k^(2*h)
  have hw : ∀ k,|w k| ≤ ε0 := by
    intro k
    have h1 : Om ν k^(2*h) ≤ (ν^2+12)^h := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (Om_sq_le p k) h
    have h0 : 0 ≤ Om ν k^(2*h) := pow_nonneg (Om_pos p k).le _
    rw [abs_of_nonneg (mul_nonneg hδb.1.le h0)]
    calc δb*Om ν k^(2*h) ≤ ε0/((ν^2+12)^h+1)*((ν^2+12)^h+1) :=
          mul_le_mul hδb.2 (by linarith) h0 (by positivity)
      _=ε0 := by field_simp
  have hem : ∀ t x,Measurable (e t x) := by
    intro t x
    have cgk : Continuous fun k => accG D ψ (v k) t x :=
      cg.comp (continuous_const.prodMk continuous_id : Continuous fun k : SlabWave => ((t,x),k))
    exact (continuous_const.mul ((symb_cont ν S T _).sub continuous_const)).sub
      ((symb_cont ν S T _).sub cgk) |>.measurable
  have hwm : Measurable w := (continuous_const.mul ((Om_cont ν).pow _)).measurable
  have hec : ∀ x k,Continuous fun t => e t x k := by
    intro x k
    have c1 : Continuous fun t => sg t x k :=
      continuous_iff_continuousAt.mpr fun t => (sgt t x k).continuousAt
    have c2 : Continuous fun t => accG D ψ (v k) t x :=
      continuous_iff_continuousAt.mpr fun t => (accG_hasDeriv_t D ψ (v k) t x).continuousAt
    exact (fc.mul continuous_const).sub (c1.sub c2)
  have he : ∀ t,0 ≤ t → t ≤ T0 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,|e t x k| ≤ ε0 := by
    intro t h1 h2 x h3 h4 k
    have q1 := k1 k; have q2 := kg t x h1 h2 h3 h4 k; have q3 := hFm t ⟨h1,h2⟩
    calc |e t x k| ≤ (|f t|)*(|C1 k-1|)+|sg t x k-accG D ψ (v k) t x| := by
          simp only [e]; rw [← abs_mul]; exact abs_sub _ _
      _ ≤ (|Fm|)*η'+η' := add_le_add (mul_le_mul (q3.trans (le_abs_self _)) q1 (abs_nonneg _) Fm0) q2
      _ ≤ (|Fm|+|F'|+1)*η' := by nlinarith
      _=ε0 := hη'ε
  have hed : ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ et ex,HasDerivAt (fun s => e s x k) et t ∧
      HasDerivAt (fun y => e t y k) ex x ∧ |et| ≤ ε0 ∧ |ex| ≤ ε0 := by
    intro t ht htT x h3 h4 k
    refine ⟨f' t*(C1 k-1)-(symb ν S T (fun k => accGt D ψ (v k) t x) k-accGt D ψ (v k) t x),
      0-(symb ν S T (fun k => accGx D ψ (v k) t x) k-accGx D ψ (v k) t x),
      ((fd t htT).mul_const _).sub ((sgt t x k).sub (accG_hasDeriv_t D ψ (v k) t x)),
      (hasDerivAt_const x _).sub ((sgx t x k).sub (accG_hasDeriv_x D ψ (v k) t x)),?_,?_⟩
    · have q1 := k1 k; have q2 := kgt t x ht.1.le ht.2.le h3 h4 k; have q3 := hF' t
      calc _ ≤ (|f' t|)*(|C1 k-1|)+|symb ν S T (fun k => accGt D ψ (v k) t x) k-accGt D ψ (v k) t x| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (|F'|)*η'+η' := add_le_add (mul_le_mul (q3.trans (le_abs_self _)) q1 (abs_nonneg _) F'0) q2
        _ ≤ (|Fm|+|F'|+1)*η' := by nlinarith
        _=ε0 := hη'ε
    · have q2 := kgx t x ht.1.le ht.2.le h3 h4 k
      rw [zero_sub,abs_neg]
      calc _ ≤ η' := q2
        _ ≤ (|Fm|+|F'|+1)*η' := by nlinarith
        _=ε0 := hη'ε
  have M := main e w hem hwm hec hw he hed τ hτ
  have hpt : ∀ t x k,1+τ*(f t-accG D ψ (v k) t x+e t x k+w k)=1+τ*(b t x k+δb*Om ν k^(2*h)) := by
    intro t x k; simp only [e,w,b]; ring
  simp only [hpt,retKernel_lambda p] at M
  exact M

end
end SlabHeat3D.EulerSum
