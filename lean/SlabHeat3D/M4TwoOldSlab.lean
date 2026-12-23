import SlabHeat3D.M4TwoNewSlab
import SlabHeat3D.M4ReadOneTen
import SlabHeat3D.M4ReadFour
import SlabHeat3D.M4ReadTwoTen
import SlabHeat3D.M4Duhamel
import SlabHeat3D.M4TwoOld
import SlabHeat3D.M4NearInv

/-!
# M4: le:twoleg on the slab, both marked legs old: the three new legs in time-square

propagator.tex, proof of le:twoleg: "If both marked legs are old ... the three new legs are
intact, so Lemma le:threeleg(ii) applies to them with cost `√R_l`: only these three legs are
placed at time `t` on the stationary path, while the already processed tensor is a
time-dependent coefficient in a fixed Hilbert space."

`new_time_synth`: for a continuous coefficient `F(t)` and a weight `|w|≤1`,
`‖∫_0^Nw(t)E_J(e^{tCᵀ}a)F(t)dt‖²≤K∫_0^N∑_l‖F_l(t)‖²dt`, the dual of the time-square
reading `slab_gr_read_ten_adj`: pairing with the integral itself, the coefficient meets the
three-leg reading of the integral at time `t`, whose square integral is at most `K‖·‖²`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor intervalIntegral
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem newCol_eq_flow (τ : ℝ) (l : I) : newCol hν hε hs τ l=mflow (D)ᵀ τ (energyPositionRow U⁻¹ l) := by
  rw [newCol,flowMat_mulVec]

theorem newCol_coord_cont (l : I) (x : J) : Continuous fun t => newCol hν hε hs t l x := by
  simp_rw [newCol_eq_flow]; exact mflow_coord_continuous _ _ x

/-- The propagated insertion is the three-leg flow of the insertion of the rows. -/
theorem insJ_newCol {j : ℕ} (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (dd : J) (t : ℝ) (z : I → Ten J j) :
    insJ sJ dd (fun _ l => newCol hν hε hs t l) z=legOp (flowMat (D)ᵀ t) (sJ 0) (legOp (flowMat (D)ᵀ t) (sJ 1)
      (legOp (flowMat (D)ᵀ t) (sJ 2) (insJ sJ dd (fun _ l => energyPositionRow U⁻¹ l) z))) := by
  rw [legOp_insJ_slot sJ hsJ,legOp_insJ_slot sJ hsJ,legOp_insJ_slot sJ hsJ]
  congr 1
  funext k l
  fin_cases k <;> simp [newCol]

theorem insJ_newCol_cont {j : ℕ} (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (dd : J) (F : ℝ → I → Ten J j) (hF : ∀ l,Continuous fun t => F t l) :
    Continuous fun t => insJ sJ dd (fun _ l => newCol hν hε hs t l) (F t) := by
  simp_rw [insJ_newCol hν hε hs sJ hsJ dd,← exp_legOp]
  have hI : Continuous fun t => insJ sJ dd (fun _ l => energyPositionRow U⁻¹ l) (F t) := by
    unfold insJ
    exact continuous_finset_sum _ fun l _ => (ContinuousLinearMap.continuous _).comp
      ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp (hF l)))
  exact (exp_cont _).clm_apply ((exp_cont _).clm_apply ((exp_cont _).clm_apply hI))

theorem read_newCol_cont {j : ℕ} (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (X : Ten J j) :
    Continuous fun t => ∑ q,read3 sJ hsJ (fun _ l => newCol hν hε hs t l) X q^2 := by
  simp only [read3]
  exact continuous_finset_sum _ fun q _ => (continuous_finset_sum _ fun y _ =>
    (continuous_finset_prod _ fun k _ => newCol_coord_cont hν hε hs _ _).mul continuous_const).pow 2

/-- **le:threeleg (ii) for the propagated new columns.** -/
theorem read_newCol_sq {j : ℕ} (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) (X : Ten J j) :
    ∫ t in (0)..N,∑ q,read3 sJ hsJ (fun _ l => newCol hν hε hs t l) X q^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*‖X‖^2 := by
  have h := slab_gr_read_ten_adj hν hε hs sJ hsJ hc hN decay (fun _ => false) (fun _ => some)
    (fun _ i i' j h1 h2 => (Option.some_injective _ h1).trans (Option.some_injective _ h2).symm) X
  refine le_trans (le_of_eq ?_) h
  congr 1; funext t
  refine sum_congr rfl fun q _ => ?_
  rw [read3_three sJ hsJ _ (fun _ => (flowMat (D)ᵀ t)ᵀ)]
  congr 2
  funext k i
  simp [transpose_transpose,offCol,newCol,position_site_row]

/-- **The three new legs in time-square, dual form.** -/
theorem new_time_synth {j : ℕ} (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (dd : J) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (F : ℝ → I → Ten J j) (hF : ∀ l,Continuous fun t => F t l) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) :
    ‖∫ t in (0)..N,wt t • insJ sJ dd (fun _ l => newCol hν hε hs t l) (F t)‖^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*∫ t in (0)..N,∑ l,‖F t l‖^2 := by
  set K := 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)
  have hK : 0<K := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    have := one_le_physRowConst ν
    positivity
  set V := fun t => insJ sJ dd (fun _ l => newCol hν hε hs t l) (F t)
  have hV : Continuous V := insJ_newCol_cont hν hε hs sJ hsJ dd F hF
  set X := ∫ t in (0)..N,wt t • V t
  set R := fun t => ∑ q,read3 sJ hsJ (fun _ l => newCol hν hε hs t l) X q^2
  have hR : Continuous R := read_newCol_cont hν hε hs sJ hsJ X
  have hRi : ∫ t in (0)..N,R t ≤ K*‖X‖^2 := read_newCol_sq hν hε hs sJ hsJ hc hN decay X
  set S := fun t => ∑ l,‖F t l‖^2
  have hS : Continuous S := continuous_finset_sum _ fun l _ => (hF l).norm.pow 2
  have e1 : ‖X‖^2=∫ t in (0)..N,wt t*inner ℝ X (V t) := by
    have hc' := (innerSL ℝ X).intervalIntegral_comp_comm ((hwt.smul hV).intervalIntegrable (μ:=MeasureTheory.volume) 0 N)
    calc ‖X‖^2=innerSL ℝ X X := by rw [innerSL_apply,real_inner_self_eq_norm_sq]
      _ = ∫ t in (0)..N,innerSL ℝ X (wt t • V t) := hc'.symm
      _ = _ := by
        congr 1; funext t; rw [innerSL_apply,real_inner_smul_right]
  have amgm : ∀ a b : ℝ,a*b ≤ (K*a^2+b^2/K)/2 := by
    intro a b
    have h0 : 0 ≤ (K*a-b)^2/K := div_nonneg (sq_nonneg _) hK.le
    have e : (K*a-b)^2/K=K*a^2+b^2/K-2*(a*b) := by field_simp; ring
    linarith
  have hpt : ∀ t ∈ Set.Icc 0 N,wt t*inner ℝ X (V t) ≤ (K*S t+R t/K)/2 := by
    intro t ht
    have eV : inner ℝ X (V t)=∑ l,inner ℝ (F t l) (qRead sJ dd (fun _ l => newCol hν hε hs t l) l X) := by
      rw [real_inner_comm]; exact inner_insJ sJ dd _ (F t) X
    have eR : R t=∑ l,‖qRead sJ dd (fun _ l => newCol hν hε hs t l) l X‖^2 :=
      (sum_norm_qRead sJ hsJ dd _ X).symm
    have hsum : |inner ℝ X (V t)| ≤ (K*S t+R t/K)/2 := by
      rw [eV,eR]
      calc |∑ l,inner ℝ (F t l) (qRead sJ dd (fun _ l => newCol hν hε hs t l) l X)|
          ≤ ∑ l,‖F t l‖*‖qRead sJ dd (fun _ l => newCol hν hε hs t l) l X‖ :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => abs_real_inner_le_norm _ _)
        _ ≤ ∑ l,(K*‖F t l‖^2+‖qRead sJ dd (fun _ l => newCol hν hε hs t l) l X‖^2/K)/2 :=
            sum_le_sum fun l _ => amgm _ _
        _ = _ := by
            simp only [S]
            rw [← sum_div,sum_add_distrib,← mul_sum,← sum_div]
    have hb : 0 ≤ (K*S t+R t/K)/2 := le_trans (abs_nonneg _) hsum
    calc wt t*inner ℝ X (V t) ≤ |wt t*inner ℝ X (V t)| := le_abs_self _
      _ = abs (wt t)*abs (inner ℝ X (V t)) := abs_mul _ _
      _ ≤ 1*((K*S t+R t/K)/2) := mul_le_mul (hw1 t ht) hsum (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hint : ∫ t in (0)..N,wt t*inner ℝ X (V t) ≤ ∫ t in (0)..N,(K*S t+R t/K)/2 :=
    integral_mono_on hN ((hwt.mul (continuous_const.inner hV)).intervalIntegrable _ _)
      ((((continuous_const.mul hS).add (hR.div_const K)).div_const 2).intervalIntegrable (μ:=MeasureTheory.volume) _ _) hpt
  have e2 : ∫ t in (0)..N,(K*S t+R t/K)/2=(K*(∫ t in (0)..N,S t)+(∫ t in (0)..N,R t)/K)/2 := by
    have c1 : Continuous fun t => K*S t := continuous_const.mul hS
    have c2 : Continuous fun t => R t/K := hR.div_const K
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (c1.intervalIntegrable _ _)
      (c2.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_div]
  have h3 : (∫ t in (0)..N,R t)/K ≤ ‖X‖^2 := by
    rw [div_le_iff₀ hK]; linarith
  have h4 : ‖X‖^2 ≤ (K*(∫ t in (0)..N,S t)+(∫ t in (0)..N,R t)/K)/2 := by
    rw [e1,← e2]; exact hint
  linarith

theorem rdCol_shift (t : ℝ) (h : Fin 2 → ℝ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) :
    (fun k i => (flowMat (D)ᵀ t)ᵀ *ᵥ rdCol hν hε hs h p τm k i)=rdCol hν hε hs (fun k => t+h k) p τm := by
  funext k i
  rw [flowMat_transpose_mulVec,rdCol,rdCol,mflow_add]

theorem readML_rd_cont {d : ℕ} (s : Fin 2 → Fin d) (hs' : Injective s) (h : Fin 2 → ℝ) (p : Fin 2 → Bool)
    (τm : Fin 2 → I → Option I) (x : ℝ → Ten J d) (hx : Continuous x) :
    Continuous fun t => ‖readML s hs' (rdCol hν hε hs (fun k => t+h k) p τm) (x t)‖^2 := by
  simp only [norm_readML_sq,readM,rdCol]
  refine continuous_finset_sum _ fun q _ => (continuous_finset_sum _ fun y _ => ?_).pow 2
  refine (continuous_finset_prod _ fun k _ => ?_).mul ((continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp hx))
  exact (mflow_coord_continuous _ _ _).comp (continuous_id.add continuous_const)

/-- **le:twoleg on the slab, both marked legs old**: for one insertion term of the rise of a
continuous input `x(t)`, propagated and averaged in time with `|w|≤1`, the reading at two old
slots is at most `K∫_0^N‖D_{s'}(t+h)x(t)‖²dt`, the reading of the input at the same slots after
the additional time `t+h`. -/
theorem two_old_slab (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')
    (dd : J) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (h : Fin 2 → ℝ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I)
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) :
    ‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') (rdCol hν hε hs h p τm)
        (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖^2 ≤
      2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
        ∫ t in (0)..N,‖readML (prevSlots s2') (prevSlots_inj s2' hs2') (rdCol hν hε hs (fun k => t+h k) p τm) (x t)‖^2 := by
  set K := 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)
  have hK : 0 ≤ K := by
    have := EulerSum.mixed_cost_pos (ν:=ν) hc
    have := one_le_physRowConst ν
    positivity
  set c := rdCol hν hε hs h p τm
  set B := ∑ r ∈ outJ (riseSlots σ),legOp (D)ᵀ r
  set G : ℝ → I → Ten J (d+3) := fun t l => NormedSpace.exp (t • B) (riseTenL σ dd l (x t))
  have hG : ∀ l,Continuous fun t => G t l := fun l =>
    (exp_cont B).clm_apply ((riseTenL σ dd l).continuous.comp hx)
  have hexpI : ∀ t,NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow U⁻¹ l) (fun l => riseTenL σ dd l (x t)))=
        insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t) := fun t =>
    exp_insJ _ (riseSlots_inj σ) _ t dd _ _
  simp_rw [hexpI]
  have hdis : ∀ k,riseSlots σ k ∉ Set.range (oldSlots σ s2') := by
    rintro k ⟨k',e⟩; exact rest_ne_slots σ (s2' k') k e
  have hI : Continuous fun t => wt t • insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t) :=
    hwt.smul (insJ_newCol_cont hν hε hs _ (riseSlots_inj σ) dd G hG)
  have hq : ∀ i,qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') dd c i
      (∫ t in (0)..N,wt t • insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t))=
        ∫ t in (0)..N,wt t • insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l)
          (fun l => qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') dd c i (G t l)) := by
    intro i
    rw [← (qReadM _ _ dd c i).intervalIntegral_comp_comm (hI.intervalIntegrable (μ:=MeasureTheory.volume) 0 N)]
    congr 1; funext t
    rw [map_smul,qReadM_insJ_dis _ _ _ hdis]
  rw [← sum_norm_qReadM _ _ dd]
  simp_rw [hq]
  have hstep : ∀ i,‖∫ t in (0)..N,wt t • insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l)
      (fun l => qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') dd c i (G t l))‖^2 ≤
        K*∫ t in (0)..N,∑ l,‖qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') dd c i (G t l)‖^2 := fun i =>
    new_time_synth hν hε hs _ (riseSlots_inj σ) dd hc hN decay _
      (fun l => (ContinuousLinearMap.continuous _).comp (hG l)) wt hwt hw1
  refine (sum_le_sum fun i _ => hstep i).trans ?_
  have hcI : ∀ i,Continuous fun t => ∑ l,‖qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') dd c i (G t l)‖^2 :=
    fun i => continuous_finset_sum _ fun l _ => ((ContinuousLinearMap.continuous _).comp (hG l)).norm.pow 2
  rw [← mul_sum,← intervalIntegral.integral_finset_sum fun i _ => (hcI i).intervalIntegrable _ _]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have e3 : ∀ t,∑ i,∑ l,‖qReadM (oldSlots σ s2') (oldSlots_inj σ s2' hs2') dd c i (G t l)‖^2=
      ∑ l,‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') c (G t l)‖^2 := by
    intro t; rw [sum_comm]; exact sum_congr rfl fun l _ => sum_norm_qReadM _ _ dd c _
  simp_rw [e3]
  refine intervalIntegral.integral_mono_on hN
    ((continuous_finset_sum _ fun l _ => ((ContinuousLinearMap.continuous _).comp (hG l)).norm.pow 2).intervalIntegrable _ _)
    ((readML_rd_cont hν hε hs _ (prevSlots_inj s2' hs2') h p τm x hx).intervalIntegrable _ _) fun t ht => ?_
  have hout : ∀ k,oldSlots σ s2' k ∈ outJ (riseSlots σ) := fun k => by
    simp only [outJ,Finset.mem_filter,Finset.mem_univ,true_and]
    rintro ⟨k',e⟩; exact rest_ne_slots σ (s2' k) k' e.symm
  have hle : ∀ l,‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') c (G t l)‖^2 ≤
      ‖readML (oldSlots σ s2') (oldSlots_inj σ s2' hs2') (rdCol hν hε hs (fun k => t+h k) p τm) (riseTenL σ dd l (x t))‖^2 := by
    intro l
    have h1 := readML_exp_out _ (oldSlots_inj σ s2' hs2') c (D)ᵀ (outJ (riseSlots σ)) (hout 0) (hout 1) t dd
      (opNorm_exp_le hn (root_symm hν zero_le_one hε hs) _ ht.1) (riseTenL σ dd l (x t))
    rw [rdCol_shift] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine (sum_le_sum fun l _ => hle l).trans ?_
  exact riseTen_read_sq σ s2' hs2' (x t).ofLp dd _

end

end SlabHeat3D
