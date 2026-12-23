import SlabHeat3D.M4RetLeg

/-!
# M4, le:gr-loc: the cut return integrated in time, open slab against the torus

`‖(∫_0^T(K_ε(t)U_ε(t)^*-K_{per}(t)P(t)^*)dt)_iW‖≤T[(c_νε(1+T)+Qe^{KT}(1+T)e^{-cR})‖W‖
+2ν^{-6}∑_{d(l)≤R}‖(E_l)_iW‖]` (growing.tex le:gr-loc: "cut `T_ret` ... at `T`").
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix Tensor FiniteMin MeasureTheory Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {J : Type} [Fintype J] [DecidableEq J]

/-- `A ↦ A_iW` as a continuous linear map. -/
def legAt {j : ℕ} (i : Fin j) (W : Ten J j) : Matrix J J ℝ →L[ℝ] Ten J j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => legOp A i W
      map_add' := fun A B => by rw [legOp_add]; rfl
      map_smul' := fun c A => by rw [legOp_smul]; rfl }

theorem legAt_apply {j : ℕ} (i : Fin j) (W : Ten J j) (A : Matrix J J ℝ) : legAt i W A=legOp A i W := rfl

end

theorem ret_int {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {T : ℝ},0 ≤ T →
      ∀ (R : ℕ) {j : ℕ} (i : Fin j) (W : Ten (SlabCoord (Site n M)) j),
      ‖legOp (∫ t in Icc (0:ℝ) T,(returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t-
          periodicReturn205 (n:=n) (M:=M) ν t)) i W‖ ≤
        T*(((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖W‖+
          2*(1/ν)^6*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖) := by
  obtain ⟨K,c,Q,hK,hc,hQ,h⟩ := ret_leg hν
  refine ⟨K,c,Q,hK,hc,hQ,?_⟩
  intro n M _ ε hε hs T hT R j i W
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hcont : Continuous fun t => returnMatrix203 U t-periodicReturn205 (n:=n) (M:=M) ν t :=
    (return_cont203 U).sub (periodic_cont205 hν)
  rw [← legAt_apply,← (legAt i W).integral_comp_comm (hcont.integrableOn_Icc)]
  have hc0 : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  set C := ((6*(1/ν)^7+4*(1/ν)^6)*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R))*‖W‖+
          2*(1/ν)^6*∑ l ∈ nearSet (n:=n) R,‖legOp (layerP (M:=M) l) i W‖
  have hb : ∀ t ∈ Icc (0:ℝ) T,‖legAt i W (returnMatrix203 U t-periodicReturn205 (n:=n) (M:=M) ν t)‖ ≤ C := by
    intro t ht
    rw [legAt_apply,ret_open_eq,ret_per_eq hν]
    refine (h n M hε hs ht.1 R i W).trans ?_
    have e1 : 1+t ≤ 1+T := by linarith [ht.2]
    have e2 : Real.exp (t*K) ≤ Real.exp (T*K) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hK)
    have e3 : 0 ≤ 1+t := by linarith [ht.1]
    simp only [C]
    gcongr
  have := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (0:ℝ) T) (by simp) hb
  rw [Real.volume_real_Icc_of_le hT,sub_zero] at this
  rw [mul_comm]; exact this

end

end SlabHeat3D.EulerSum
