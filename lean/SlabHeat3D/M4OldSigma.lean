import SlabHeat3D.M4OneOldDesc
import SlabHeat3D.M4NewestPerm

/-!
# M4: one old rise term of the descent (le:gr-identities, second line)

growing.tex, proof of le:gr-identities: "For `i>0`, a descent containing an old leg is read first
through that pair." A rise term `σ ∉ newest` has an old leg among the descent slots `0,1,2`
(`has_old_slot`). If a new leg is also read there, the pair (new, old) is read
(`read3_le_two`, `newOld_desc`); otherwise the two other descent slots are old too and the pair of
old legs is read (`rc_old_two`) with the time-square of the previous level
(`TwoRd`, `brk_sq_int`). `rc_old_sigma` bounds the return column of the term by the sum of both.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **A term that is not newest has an old leg among the descent slots.** -/
theorem has_old_slot {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (h : EulerSum.hasOld197 σ) :
    ∃ q : Fin 3,firstThree d q ∉ Set.range (riseSlots σ) := by
  by_contra hc
  push Not at hc
  choose f hf using hc
  have hfi : Injective f := fun a b hab => firstThree_inj d (by rw [← hf a,← hf b,hab])
  have hfs : Surjective f := Finite.surjective_of_injective hfi
  have hall : ∀ k : Fin 3,(riseSlots σ k).val < 3 := fun k => by
    obtain ⟨q,rfl⟩ := hfs k; rw [hf q]; simp [firstThree]
  unfold EulerSum.hasOld197 at h
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
  simp only [riseSlots] at h0 h1 h2
  rcases h with h|h|h
  · exact absurd h0 (by simpa using h)
  · exact absurd h1 (by simpa using h)
  · exact absurd h2 (by simpa using h)

theorem vec2_inj {α : Type*} {a b : α} (h : a ≠ b) : Injective ![a,b] := by
  intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The return column of one rise term that is not newest.** -/
theorem rc_old_sigma (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (hσ : EulerSum.hasOld197 σ) (dd : J)
    {C N Ut R B : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hNT : N ≤ T) (hTw : ∀ t ∈ Icc 0 N,TwoRd hν hε hs (x t) T A) :
    √(∑ t,slotReturnColumn (U)⁻¹ (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))).ofLp t^2) ≤
      √(physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))+
        √(physRowConst ν)*(physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut)) := by
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  have hN : 0 ≤ N := hU.trans hUN
  set NOB := physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut)
  set TWO := physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))
  have hTWO : 0 ≤ √TWO := Real.sqrt_nonneg _
  have hNOB : 0 ≤ √(physRowConst ν)*NOB := by
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
    have := EulerSum.delay193_pos hU
    positivity
  obtain ⟨qo,hqo⟩ := has_old_slot σ hσ
  obtain ⟨mo,hmo⟩ := old_slot σ hqo
  rw [return_read_sq,show (WithLp.toLp 2 Y.ofLp : Ten J (d+3))=Y from rfl]
  by_cases hB : ∃ qn,qn ≠ qo ∧ firstThree d qn ∈ Set.range (riseSlots σ)
  · obtain ⟨qn,hne,k1,hk1⟩ := hB
    obtain ⟨q3,h1,h2⟩ := fin3_third' qn qo hne
    set e : Fin 2 → Fin 3 := ![qn,qo]
    have he : Injective e := vec2_inj hne
    have hk0 : ∀ k,e k ≠ q3 := fun k => by fin_cases k <;> simp [e,h1,h2]
    have h3 := read3_le_two (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i) q3 e he hk0
      (physRowConst_nonneg ν) (fun i => posRow_length hν hε hs i) dd Y
    have es : firstThree d ∘ e=newOld σ k1 mo := by
      funext k; fin_cases k
      · exact hk1.symm
      · exact hmo.symm
    have ec : (fun k : Fin 2 => (fun (_ : Fin 3) (i : I) => energyPositionRow (U)⁻¹ i) (e k))=
        rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some) := by
      funext k i; exact (rdCol_zero_pos hν hε hs k i).symm
    rw [ec,norm_readML_congr es _ (newOld_inj σ k1 mo)] at h3
    have hd := newOld_desc hν hε hs σ k1 mo dd hn hc hU hUN hR decay hCl hμ hκ hloc x hx wt hwt hw1 hX hA
      (hUN.trans hNT) (fun t ht => hTw t ⟨ht.1,ht.2.trans hUN⟩)
    have hsq : ∑ q,read3 (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i) Y q^2 ≤
        (√(physRowConst ν)*NOB)^2 := by
      refine h3.trans ?_
      rw [mul_pow,Real.sq_sqrt hP]
      gcongr
    calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i) Y q^2)
        ≤ √((√(physRowConst ν)*NOB)^2) := Real.sqrt_le_sqrt hsq
      _ = √(physRowConst ν)*NOB := Real.sqrt_sq hNOB
      _ ≤ _ := le_add_of_nonneg_left hTWO
  · push Not at hB
    obtain ⟨q1,q2,h01,h02,h12⟩ := fin3_other qo
    obtain ⟨m1,hm1⟩ := old_slot σ (hB q1 h01.symm)
    obtain ⟨m2,hm2⟩ := old_slot σ (hB q2 h02.symm)
    set s2' : Fin 2 → Fin d := ![m1,m2]
    have hs2' : Injective s2' := vec2_inj fun e12 => h12 (firstThree_inj d (hm1.symm.trans (e12 ▸ hm2)))
    set e : Fin 2 → Fin 3 := ![q1,q2]
    have he : Injective e := vec2_inj h12
    have hk0 : ∀ k,e k ≠ qo := fun k => by fin_cases k <;> simp [e,h01.symm,h02.symm]
    have hold : ∀ k,firstThree d (e k)=riseRest σ (s2' k) := fun k => by
      fin_cases k
      · exact hm1.symm
      · exact hm2.symm
    have h2 := rc_old_two hν hε hs hn σ s2' hs2' e he qo hk0 hold dd hc hN decay x hx wt hwt hw1
    rw [return_read_sq,show (WithLp.toLp 2 Y.ofLp : Ten J (d+3))=Y from rfl] at h2
    have hint : ∫ t in (0)..N,‖readML (prevSlots s2') (prevSlots_inj s2' hs2')
        (rdCol hν hε hs (fun k => t+0) (fun _ => false) (fun _ => some)) (x t)‖^2 ≤
          A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)) := by
      have hc2 : ContinuousOn (fun t => (A*brk n (t+0))^2) (uIcc 0 N) := by
        rw [uIcc_of_le hN]
        exact ((brk_cont n le_rfl).mono Icc_subset_Ici_self).const_smul (A^2) |>.congr fun t _ => by
          simp only [smul_eq_mul]; ring
      refine (intervalIntegral.integral_mono_on hN
        ((readML_rd_cont hν hε hs (prevSlots s2') (prevSlots_inj s2' hs2') (fun _ => 0) (fun _ => false)
          (fun _ => some) x hx).intervalIntegrable _ _) hc2.intervalIntegrable fun t ht => ?_).trans ?_
      · have := hTw t ht (prevSlots s2') (prevSlots_inj s2' hs2') t (fun k => t+0) ht.1 (fun k => by simp)
          (fun k => by simp; exact ht.2.trans hNT) (fun _ => false) (fun _ => some)
          (fun _ => fun i i' y h1 h2 => Option.some.inj (h1.trans h2.symm))
        have hbt := brk_nonneg n ht.1
        simp only [add_zero] at this ⊢
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      · simp_rw [mul_pow]
        rw [intervalIntegral.integral_const_mul]
        gcongr
        exact brk_sq_int hn hN hNB le_rfl
    have hsq : ∑ q,read3 (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i) Y q^2 ≤ TWO := by
      refine h2.trans ?_
      have : 0 ≤ 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C) := by positivity
      simp only [TWO]
      gcongr
    exact (Real.sqrt_le_sqrt hsq).trans (le_add_of_nonneg_right hNOB)

end

end SlabHeat3D
