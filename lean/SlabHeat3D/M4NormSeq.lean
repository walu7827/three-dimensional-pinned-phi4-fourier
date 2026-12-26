import SlabHeat3D.M4ZPol
import SlabHeat3D.M4EnergySeq
import SlabHeat3D.M4DFRead
import SlabHeat3D.DiagonalDriftSecondLine

/-!
# M4: the norms of the trial and the diagonal grade family, along the sequence

technical.tex, (289)–(290) read as norms. Three inputs of the final assembly of (weak):

* `zpol_norm_seq`: `‖Z_pol(r)‖_+\le s` uniformly on `[0,B_*]` and `‖Z_pol(B_*)‖_+\le a_k`, `a` exponentially
  small. It combines `lam_zPol_sq_le` (`‖Z_pol‖_+^2\le\frac{1+ρ}{1-e^{-c}}\mathcal E`) with `energy_seq`
  (`\mathcal E\le C_e`, `\mathcal E(B_*)\le η_k`), for every weight `c` with `e^{3c}\le(1+ξ)^2`.
* `F_norm_ge`: `‖O_2C‖\ge1` for a normalized symmetric source, from the Gram identity
  `‖O_2C‖^2=2⟨C,EC⟩\ge2(1-ερ)|C|^2`.
* `dge_family_seq`: diagonal grade estimates on every level `j\le m+3` with one common rate
  `e^{C(2m+9)^4}\le e^{C_d(m+3)^4}` (`diagonal_drift_second_line` with `b=2m+8`); its smallness
  `ε e^{C(b+1)^4}\le1/10` holds eventually because the rate is coarse and `ε` negligible.
-/

namespace SlabHeat3D
open Filter Topology Finset Set MeasureTheory FiniteMin Matrix Tensor EulerSum
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs

/-- **`‖O_2C‖\ge1` for a normalized symmetric source.** `‖O_2C‖^2=2!⟨C,EC⟩\ge2(1-ερ)|C|^2\ge|C|^2`. -/
theorem F_norm_ge {r0 : ℝ} {O : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD0 : DiagonalGradeEstimate (U) 1 1 ε r0 O E Q) (hεr : ε*r0 ≤ 1/2)
    {C : Matrix J J ℝ} (hC : ∀ a b,C a b=C b a) (hC1 : ‖(WithLp.toLp 2 (matSlot C) : Ten J 2)‖=1) :
    1 ≤ ‖o2Lin one_pos zero_le_one hε hs C‖ := by
  have ha : SlotSymmetric (matSlot C) := matSlot_symm hC
  have e1 : o2Lin one_pos zero_le_one hε hs C=
      (slotObservable one_pos zero_le_one hε (d:=2*0) (U) (matSlot C)).val :=
    o2_slot one_pos zero_le_one hε hs C
  set a : SlotArray J (2*0+2) := matSlot C with had
  have hsum : ∑ t,a t^2=1 := by
    have h := hC1
    rw [EuclideanSpace.norm_eq] at h
    have h2 : ∑ t,‖(WithLp.toLp 2 (matSlot C) : Ten J 2) t‖^2=1 := by
      have := Real.sqrt_eq_one.1 h; exact this
    simpa [Real.norm_eq_abs,sq_abs] using h2
  have hg := real_gram_pair one_pos zero_le_one hε hD0 ha ha
  rw [real_inner_self_eq_norm_sq] at hg
  have hsplit : ∑ t,a t*((E (symC a ha)).val t).re =
      ∑ t,a t^2+∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_
    simp only [Pi.sub_apply, Complex.sub_re, symC, cSlots, Complex.ofReal_re]; ring
  have hcs := sum_mul_re_le (fun t => -a t) ((E (symC a ha)).val-(symC a ha).val)
  have hnear := hD0.near (symC a ha)
  have hL : cLength (symC a ha).val=Real.sqrt (∑ t,a t^2) := cLength_cSlots_sq a
  have hL' : Real.sqrt (∑ t,(fun t => -a t) t^2)=1 := by
    simp only [neg_sq]; rw [hsum,Real.sqrt_one]
  rw [hL,hsum,Real.sqrt_one] at hnear
  rw [hL'] at hcs
  have h2 : -(ε*r0) ≤ ∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re := by
    have : ∑ t,(fun t => -a t) t*(((E (symC a ha)).val-(symC a ha).val) t).re=
        -∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [this] at hcs; linarith
  rw [hsplit,hsum] at hg
  have hf : ((2*0+2).factorial:ℝ)=2 := by norm_num [Nat.factorial]
  rw [hf] at hg
  rw [e1]
  have hn0 := norm_nonneg (slotObservable one_pos zero_le_one hε (d:=2*0) (U) (matSlot C)).val
  have hsq : 1 ≤ ‖(slotObservable one_pos zero_le_one hε (d:=2*0) (U) (matSlot C)).val‖^2 := by
    rw [hg]; linarith
  nlinarith

end slab

variable {nS : ℕ → ℕ}

theorem exp_mono_le4 {A a x X : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hx : 0 ≤ x) (hxX : x ≤ X) :
    Real.exp (a*x^4) ≤ Real.exp (A*X^4) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : x^4 ≤ X^4 := pow_le_pow_left₀ hx hxX 4
  have h2 : 0 ≤ X^4 := by have : 0 ≤ X := hx.trans hxX; positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_right haA h2]

/-- A square root of an exponentially small sequence is exponentially small. -/
theorem ExpSmall.sqrt_abs {f : ℕ → ℝ} (hf : ExpSmall nS f) : ExpSmall nS (fun k => Real.sqrt |f k|) := by
  obtain ⟨b,hb,h⟩ := hf
  refine ⟨b/2,by positivity,?_⟩
  filter_upwards [h] with k hk
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt |f k| ≤ Real.sqrt (cutError b (nS k)) := Real.sqrt_le_sqrt hk
    _ = cutError (b/2) (nS k) := by
        unfold cutError
        rw [show -(b*(cutDegree (nS k):ℝ))=-(b/2*(cutDegree (nS k):ℝ))+-(b/2*(cutDegree (nS k):ℝ)) by ring,
          Real.exp_add,Real.sqrt_mul_self (Real.exp_pos _).le]

set_option maxHeartbeats 16000000 in
/-- **The weighted norms of the trial along the sequence.** -/
theorem zpol_norm_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {Cd : ℝ} (hCd : 0 ≤ Cd) :
    ∃ c3 : ℝ,0<c3 ∧ ∀ c : ℝ,0<c → c ≤ c3 → ∃ (sS : ℝ) (aS : ℕ → ℝ),0 ≤ sS ∧ ExpSmall nS aS ∧
      ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      (∀ a b,C a b=C b a) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) →
      (∀ j,0 ≤ rg j) → (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) →
      (∀ r ∈ Icc 0 (testB (nS k)),‖lamV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
          (zPol (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) (mStar (nS k)) (mTest (nS k)) r)‖ ≤ sS) ∧
      ‖lamV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
          (zPol (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k))) C (Pstar (nS k)) (mStar (nS k)) (mTest (nS k)) (testB (nS k)))‖ ≤ aS k := by
  classical
  obtain ⟨ξ,Ce,hξ0,hξ1,ηS,hηS,hev⟩ := energy_seq one_pos nS MS εS hn haM hM hε0 hs hε hℓ hnε hC0 hco ι a τ z hdat
  have hlog : 0 < Real.log (1+ξ) := Real.log_pos (by linarith)
  refine ⟨2/3*Real.log (1+ξ),by positivity,fun c hc hc3 => ?_⟩
  have hcξ : Real.exp (3*c) ≤ (1+ξ)^2 := by
    have h1 : Real.exp (3*c) ≤ Real.exp (2*Real.log (1+ξ)) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (2*Real.log (1+ξ))=(1+ξ)^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log (by linarith),sq]
    rw [h2] at h1; exact h1
  set K : ℝ := (1+1/2)/(1-Real.exp (-c)) with hKd
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hK0 : 0 ≤ K := div_nonneg (by norm_num) (by linarith)
  refine ⟨Real.sqrt (K*max Ce 0),fun k => Real.sqrt K*Real.sqrt |ηS k|,Real.sqrt_nonneg _,
    hηS.sqrt_abs.const_mul hn _,?_⟩
  -- smallness of `ερ`
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  have cρ : Coarse nS (fun k => Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) :=
    (coarse_mStar_exp nS hn hCd).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine exp_mono_le4 hCd le_rfl (Nat.cast_nonneg _) ?_
      have := mTest_le (nS k); push_cast; exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1))
  have e3 : ∀ᶠ k in atTop,εS k*Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4) ≤ 1/2 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hev,e3] with k hk hερ
  intro C hC hC1 rg Og Eg Qg hD hrg0 hrgle
  have hρ0 : ∀ j,0 ≤ εS k*rg j := fun j => mul_nonneg (hε0 k) (hrg0 j)
  have hρ : ∀ j,εS k*rg j ≤ 1/2 := fun j => le_trans (mul_le_mul_of_nonneg_left (hrgle j) (hε0 k)) hερ
  have hmm : mTest (nS k)+1 ≤ mStar (nS k) := by have := mTest_le (nS k); omega
  obtain ⟨hE1,hE2⟩ := hk (WithLp.toLp 2 (matSlot C)) (matSlot_symm hC) hC1
  have key : ∀ r,‖lamV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c
      (zPol (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
        (testChi (testB (nS k))) C (Pstar (nS k)) (mStar (nS k)) (mTest (nS k)) r)‖^2 ≤
      K*testE one_pos (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k))
          (a k) (τ k) (z k) (testChi (testB (nS k))) (WithLp.toLp 2 (matSlot C)) (Pstar (nS k)) (mTest (nS k)) ξ r :=
    fun r => lam_zPol_sq_le (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
      (testChi (testB (nS k))) C (Pstar (nS k)) (mStar (nS k)) (mTest (nS k)) hmm hc hξ0.le hcξ rg Og Eg Qg
      (fun j hj => hD j (by omega)) hρ0 hρ (testChi_cont _) r
  refine ⟨fun r hr => ?_,?_⟩
  · refine (le_abs_self _).trans (Real.abs_le_sqrt ((key r).trans ?_))
    exact mul_le_mul_of_nonneg_left ((hE1 r hr).trans (le_max_left _ _)) hK0
  · rw [← Real.sqrt_mul hK0]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ((key _).trans ?_))
    exact mul_le_mul_of_nonneg_left (hE2.trans (le_abs_self _)) hK0

/-- **Diagonal grade estimates on the levels of the trial, with one coarse rate.** -/
theorem dge_family_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ)) :
    ∃ Cd : ℝ,0 ≤ Cd ∧ ∀ᶠ k in atTop,
      ∃ (rg : ℕ → ℝ) (Og : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
        (Eg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
        (Qg : ∀ j,symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      (∀ j,j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (rg j) (Og j) (Eg j) (Qg j)) ∧
      (∀ j,0 ≤ rg j) ∧ (∀ j,rg j ≤ Real.exp (Cd*((mTest (nS k)+3:ℕ):ℝ)^4)) := by
  classical
  set Cg : ℝ := max (diagonalExponent 1 1) 0 with hCgd
  have hCg : 0 ≤ Cg := le_max_right _ _
  refine ⟨81*Cg,by positivity,?_⟩
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := le_trans (by have := hε0 0; positivity) (hnε1 0)
  have hεN : Negl nS εS := negl_eps hn hℓ10 hnε1
  set b : ℕ → ℕ := fun k => 2*mTest (nS k)+8 with hbd
  have hb4 : ∀ k,(((b k:ℕ):ℝ)+1)^4 ≤ 81*((mTest (nS k)+3:ℕ):ℝ)^4 := fun k => by
    have h1 : ((b k:ℕ):ℝ)+1 ≤ 3*((mTest (nS k)+3:ℕ):ℝ) := by simp only [b]; push_cast; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    calc _ ≤ (3*((mTest (nS k)+3:ℕ):ℝ))^4 := h2
      _ = _ := by ring
  have cρ : Coarse nS (fun k => Real.exp (Cg*(((b k:ℕ):ℝ)+1)^4)) :=
    (coarse_mStar_exp nS hn (C:=81*Cg) (by positivity)).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have h3 : ((mTest (nS k)+3:ℕ):ℝ) ≤ (mStar (nS k):ℝ)+1 := by
        have := mTest_le (nS k); exact_mod_cast (by omega : mTest (nS k)+3 ≤ mStar (nS k)+1)
      have h4 := pow_le_pow_left₀ (by positivity) h3 4
      have := mul_le_mul_of_nonneg_left (hb4 k) hCg
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 81*Cg by positivity)
      nlinarith)
  have e3 : ∀ᶠ k in atTop,εS k*Real.exp (Cg*(((b k:ℕ):ℝ)+1)^4) ≤ 1/10 :=
    ((hεN.mul_coarse hn cρ).tendsto hn).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [e3] with k hsm
  have hex : ∀ j,∃ (O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ))
      (E : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1))
      (Q : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1) →ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*j+1+1)),
      j ≤ mTest (nS k)+3 → DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k)
        (Real.exp (Cg*(((b k:ℕ):ℝ)+1)^4)) O E Q := by
    intro j
    by_cases hj : j ≤ mTest (nS k)+3
    · obtain ⟨O,E,Q,h⟩ := diagonal_drift_second_line (n:=nS k) (M:=MS k) (k:=2*j+1) one_pos zero_le_one
        (hε0 k) (hs k) (b:=b k) (by simp only [b]; omega) (le_max_left _ _) hsm
      exact ⟨O,E,Q,fun _ => h⟩
    · exact ⟨0,LinearEquiv.refl ℂ _,0,fun h => absurd h hj⟩
  choose Og Eg Qg hD using hex
  refine ⟨fun _ => Real.exp (Cg*(((b k:ℕ):ℝ)+1)^4),Og,Eg,Qg,fun j hj => hD j hj,
    fun _ => (Real.exp_pos _).le,fun _ => Real.exp_le_exp.2 ?_⟩
  have := mul_le_mul_of_nonneg_left (hb4 k) hCg
  linarith

end
end SlabHeat3D
