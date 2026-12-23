import SlabHeat3D.M4OneOld
import SlabHeat3D.M4PosLocal
import SlabHeat3D.M4OffMap
import SlabHeat3D.M4TwoStep
import SlabHeat3D.M4TwoOldSlab
import SlabHeat3D.M4TwoLevel

/-!
# M4: a descent with one old leg, at one time and integrated (le:gr-identities, second line)

growing.tex, proof of le:gr-identities: "At each outermost reading cut at `U_*`. Beyond `U_*` the
cost above ... is negligible when a new leg is read ... In this short interval the read one-leg
matrices may be restricted to distance `n^{2/10000}` at cost `e^{C(1+t)-cn^{2/10000}}`. When one
new and one old leg are read and `i>0`, reading the rise leg and the old leg at the previous level
gains `n^{-1/2}` (Lemma le:twoleg)."

At the time `t` the new leg meets the insertion with the two-time covariance `k_{il}`, at most
`Kϱ(t)` and `C_le^{κt}e^{-μ dist(i,l)}`; grouped by offsets (`newOld_t`) and read at the previous
level (`TwoRd`), it costs `PA·brk(0)·(Kϱ(t)e(2(1+R))³+C_le^{κt}e^{-μR/2}S)` (`newOld_two`). Beyond
`U` the crude bound `√P³Kϱ(t)‖x‖` of a read new leg is used (`newOld_crude`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem offCol_pos (i : I) : offCol U false (fun j => some j) i=energyPositionRow (U)⁻¹ i := by
  simp only [offCol]
  funext c; rcases c with c|c <;> rfl

theorem newCol_zero (l : I) : newCol hν hε hs 0 l=energyPositionRow (U)⁻¹ l := by
  rw [newCol,flowMat_mulVec,show mflow (D)ᵀ 0=ContinuousLinearMap.id ℝ _ by simp [mflow]; rfl]; rfl

/-- **A new and an old leg at the time `t`**, grouped by offsets. -/
theorem newOld_t {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl)
    (hloc : ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : Ten J (d+1)) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) (fun _ => false) (fun _ => some))
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      ∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ)))*
        physRowConst ν*‖readML (riseOld m0) (riseOld_inj m0)
          (rdCol hν hε hs ![0,t] ![true,false] ![offMap δ,fun j => some j]) x‖ := by
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  refine newOld_read hν hε hs σ k1 m0 dd _ _ _ x offMap offMap_cover _ (fun δ => le_min (by
      have := mark_decay_pos ht; positivity) (by positivity)) (fun δ i l hδ => le_min ?_ ?_)
  · have h1 := newCol_entry hν hε hs hc le_rfl ht (by simpa using decay) false (fun j => some j) l i
    rw [newCol_zero] at h1
    simpa [rdCol] using h1
  · have hsym : slabDistance l i=offLen δ := by
      rw [← offMap_dist hδ]; unfold slabDistance; rw [slab_steps_symm]
    have := hloc l i
    rw [hsym] at this
    simpa [rdCol,offCol_pos,neg_mul] using this

/-- **With the previous level read** (`TwoRd`). -/
theorem newOld_two {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ R : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hR : 0<R)
    (hloc : ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : Ten J (d+1)) {T A : ℝ} (hA : 0 ≤ A) (htT : t ≤ T) (hx : TwoRd hν hε hs x T A) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) (fun _ => false) (fun _ => some))
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*markDecay t*(Real.exp 1*(2*(1+R))^3)+
        Cl*Real.exp (t*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3) := by
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hm := (mark_decay_pos ht).le
  have hP := physRowConst_nonneg ν
  have hb := brk_nonneg n (le_refl (0:ℝ))
  refine (newOld_t hν hε hs σ k1 m0 dd hc ht decay hCl hloc x).trans ?_
  have hrd : ∀ δ : Off n M,‖readML (riseOld m0) (riseOld_inj m0)
      (rdCol hν hε hs ![0,t] ![true,false] ![offMap δ,fun j => some j]) x‖ ≤ A*brk n 0 := by
    intro δ
    refine hx (riseOld m0) (riseOld_inj m0) 0 ![0,t] le_rfl (fun k => ?_) (fun k => ?_) _ _ (fun k => ?_)
    · fin_cases k <;> simp [ht]
    · fin_cases k <;> simp [htT,(ht.trans htT)]
    · fin_cases k
      · exact offMap_inj δ
      · intro i i' y h1 h2; simp only [Matrix.cons_val_one,Matrix.cons_val_fin_one] at h1 h2
        exact Option.some.inj (h1.trans h2.symm)
  calc ∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ)))*
        physRowConst ν*‖readML (riseOld m0) (riseOld_inj m0)
          (rdCol hν hε hs ![0,t] ![true,false] ![offMap δ,fun j => some j]) x‖
      ≤ ∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ)))*
          physRowConst ν*(A*brk n 0) := sum_le_sum fun δ _ => by
        have : 0 ≤ min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ))) :=
          le_min (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hrd δ) (by positivity)
    _ = physRowConst ν*(A*brk n 0)*∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t)
          ((Cl*Real.exp (t*κ))*Real.exp (-μ*(offLen δ:ℝ))) := by rw [mul_sum]; exact sum_congr rfl fun δ _ => by ring
    _ ≤ _ := by
        gcongr
        exact offset_cut hμ hR (by positivity) (by positivity)

/-- **The crude bound** of a read new leg. -/
theorem newOld_crude {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (x : Ten J (d+1)) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) (fun _ => false) (fun _ => some))
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      √(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*‖x‖ := by
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hm := (mark_decay_pos ht).le
  have ecol : (fun (_ : Fin 3) l => energyPositionRow (U)⁻¹ l)=(fun (_ : Fin 3) l => newCol hν hε hs 0 l) := by
    funext k l; rw [newCol_zero]
  rw [ecol]
  have h1 := meet1_slab hν hε hs (newOld σ k1 m0) (newOld_inj σ k1 m0) (riseSlots σ) (riseSlots_inj σ) dd hc
    le_rfl (fun _ => t) ht (fun _ => le_rfl) (fun _ => by simpa using decay) (fun _ => false) (fun _ => some)
    (fun _ => fun i i' y h1 h2 => Option.some.inj (h1.trans h2.symm)) (fun l => riseTenL σ dd l x) (k1:=k1) rfl
    (by rintro ⟨k,hk⟩; exact rest_ne_slots σ m0 k hk.symm)
  have hw : ∑ l,‖riseTenL σ dd l x‖^2 ≤ ‖x‖^2 := riseTen_norm x.ofLp σ dd
  rw [← norm_readML_sq] at h1
  have h2 : ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) (fun _ => false) (fun _ => some))
      (insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs 0 l) (fun l => riseTenL σ dd l x))‖^2 ≤
      (√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*‖x‖)^2 := by
    refine h1.trans ?_
    rw [zero_add]
    have hsq : (√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*‖x‖)^2=
        physRowConst ν*physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay t)^2*physRowConst ν*‖x‖^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h2

/-- `∫_a^bϱ≤13(1+a)^{-1/13}`. -/
theorem mark_int_tail {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b,markDecay t ≤ 13*EulerSum.delay193 a := by
  have e := intervalIntegral.integral_comp_add_right markDecay (a:=0) (b:=b-a) a
  rw [zero_add,sub_add_cancel] at e
  rw [← e,intervalIntegral.integral_of_le (by linarith),← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact EulerSum.delay193_integral (R:=b-a) (by linarith) ha

theorem mark_cont_on {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ContinuousOn markDecay (uIcc a b) := by
  rw [uIcc_of_le hab]
  refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht => ?_
  left; linarith [ht.1]

/-- **A descent through a new and an old leg of one rise term**, integrated over the time. -/
theorem newOld_desc {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    (hn : 0<n) {C N Ut R : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R)
    (decay : ∀ u ∈ Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ l i : I,|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (energyPositionRow (U)⁻¹ i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hUT : Ut ≤ T) (hTw : ∀ t ∈ Icc 0 Ut,TwoRd hν hε hs (x t) T A) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some))
        (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖ ≤
      physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut) := by
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hP := physRowConst_nonneg ν
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  set K := EulerSum.mixedCost44 ν C
  set c0 := rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => (some : I → Option I))
  set L := readML (newOld σ k1 m0) (newOld_inj σ k1 m0) c0
  set B := ∑ r ∈ outJ (riseSlots σ),legOp (D)ᵀ r
  set G : ℝ → I → Ten J (d+3) := fun t l => NormedSpace.exp (t • B) (riseTenL σ dd l (x t))
  have hG : ∀ l,Continuous fun t => G t l := fun l =>
    (exp_cont B).clm_apply ((riseTenL σ dd l).continuous.comp hx)
  have hexpI : ∀ t,NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))=
        insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t) := fun t =>
    exp_insJ _ (riseSlots_inj σ) _ t dd _ _
  set F : ℝ → Ten J (d+3) := fun t => wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  have hF : Continuous F := by
    have e : F=fun t => wt t • insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t) :=
      funext fun t => by simp only [F,hexpI]
    rw [e]; exact hwt.smul (insJ_newCol_cont hν hε hs _ (riseSlots_inj σ) dd G hG)
  set Q : ℝ → ℝ := fun t => ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0)
      (rdCol hν hε hs (fun _ => t) (fun _ => false) (fun _ => some))
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))‖
  have hpt : ∀ t ∈ Icc 0 N,‖L (F t)‖ ≤ Q t := by
    intro t ht
    simp only [F]
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    have h1 := exp_read_shift hν hε hs (newOld σ k1 m0) (newOld_inj σ k1 m0) ht.1 (fun _ => 0) (fun _ => false)
      (fun _ => some) dd (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
    simp only [add_zero] at h1
    calc abs (wt t)*‖L (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖
        ≤ 1*Q t := mul_le_mul (hw1 t ht) h1 (norm_nonneg _) zero_le_one
      _ = Q t := one_mul _
  have piece : ∀ a b,0 ≤ a → a ≤ b → b ≤ N → ∀ g : ℝ → ℝ,ContinuousOn g (uIcc a b) →
      (∀ t ∈ Icc a b,Q t ≤ g t) → ‖L (∫ t in a..b,F t)‖ ≤ ∫ t in a..b,g t := by
    intro a b ha hab hbN g hg hle
    rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable a b)]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun t ht => ?_)
      hg.intervalIntegrable
    have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
    exact (hpt t ⟨ha.trans ht'.1,ht'.2.trans hbN⟩).trans (hle t ht')
  change ‖L (∫ t in (0)..N,F t)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=Ut) (hF.intervalIntegrable 0 Ut)
    (hF.intervalIntegrable Ut N),map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · set E1 := Real.exp 1*(2*(1+R))^3
    set S1 := Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3
    have hS1 : 0 ≤ S1 := by positivity
    have hE1 : 0 ≤ E1 := by positivity
    refine (piece 0 Ut le_rfl hU hUN (fun t => physRowConst ν*(A*brk n 0)*(K*markDecay t*E1+S1)) ?_
      (fun t ht => ?_)).trans ?_
    · exact continuousOn_const.mul (((continuousOn_const.mul (mark_cont_on le_rfl hU)).mul continuousOn_const).add
        continuousOn_const)
    · refine (newOld_two hν hε hs σ k1 m0 dd hc ht.1 (fun u hu => decay u ⟨hu.1,hu.2.trans (ht.2.trans hUN)⟩)
        hCl hμ hR (hloc t ht.1) (x t) hA (ht.2.trans hUT) (hTw t ht)).trans ?_
      have hm := (mark_decay_pos ht.1).le
      have he : Real.exp (t*κ) ≤ Real.exp (Ut*κ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hκ)
      have h2 : Cl*Real.exp (t*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3 ≤ S1 := by simp only [S1]; gcongr
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    · have hint : ∫ t in (0)..Ut,markDecay t ≤ 13 := by
        have := mark_int_tail le_rfl hU
        simpa [EulerSum.delay193] using this
      have hmi : IntervalIntegrable markDecay MeasureTheory.volume 0 Ut := (mark_cont_on le_rfl hU).intervalIntegrable
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        ((hmi.const_mul K).mul_const E1) intervalIntegrable_const,intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
      gcongr
  · refine (piece Ut N hU hUN le_rfl (fun t => √(physRowConst ν^3)*K*X*markDecay t)
      (continuousOn_const.mul (mark_cont_on hU hUN)) (fun t ht => ?_)).trans ?_
    · have ht0 : 0 ≤ t := hU.trans ht.1
      have htN : t ∈ Icc 0 N := ⟨ht0,ht.2⟩
      refine (newOld_crude hν hε hs σ k1 m0 dd hc ht0 (fun u hu => decay u ⟨hu.1,hu.2.trans ht.2⟩) (x t)).trans ?_
      have hm := (mark_decay_pos ht0).le
      calc √(physRowConst ν^3)*(K*markDecay t)*‖x t‖ ≤ √(physRowConst ν^3)*(K*markDecay t)*X := by
            gcongr; exact hX t htN
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]
      have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hU.trans hUN⟩)
      gcongr
      exact mark_int_tail hU hUN

end

end SlabHeat3D
