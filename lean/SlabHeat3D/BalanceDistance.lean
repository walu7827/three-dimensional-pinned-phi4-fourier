import SlabHeat3D.BalanceRestart
import SlabHeat3D.IncrementEnergy
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem balance_moment (p : Bool) (t : ℝ≥0) :
    MemLp (bathBalance (n:=n) (M:=M) ν g ε p t) 2 μ₀ ∧
    (∫ z, bathBalance ν g ε p t z ^ 2 ∂μ₀)=(t:ℝ)*area M := by
  rcases eq_or_lt_of_le (zero_le t) with e|ht
  · subst t
    have a : bathBalance (n:=n) (M:=M) ν g ε p 0=0 := by
      funext z
      simp [bathBalance,recordQ,signedFaceSum,faceRecordHeat,recordS]
    rw [a]
    simp
  obtain ⟨q,s,_⟩ := equilibrium_heat_fluctuation (M:=M) hν hg he hn ht
  have a := equilibrium_physical_heat_isometry (M:=M) hν hg he hn t
  cases p
  · have l := equilibrium_heat_reflection (M:=M) hν hg he hn ht
    have b := (l.comp (u:=fun r : ℝ => r^2) (measurable_id.pow_const 2)).integral_eq
    exact ⟨s.sub q,b.symm.trans a⟩
  · exact ⟨q.add s,a⟩

def balanceVector (p : Bool) (t : ℝ≥0) : Lp ℝ 2 μ₀ :=
  (balance_moment hν hg he hn p t).1.toLp _

theorem balance_distance (p : Bool) (a b : ℝ≥0) (hab : a≤b) :
    ‖balanceVector (M:=M) hν hg he hn p b-balanceVector (M:=M) hν hg he hn p a‖^2=
      area M*((b:ℝ)-a) := by
  let F := balanceVector (M:=M) hν hg he hn p
  have c (t : ℝ≥0) : (F t : Ω → ℝ)=ᵐ[μ₀] bathBalance ν g ε p t :=
    (balance_moment hν hg he hn p t).1.coeFn_toLp
  have r := balance_restart (n:=n) (M:=M) hν hg he p a (b-a)
  rw [add_tsub_cancel_of_le hab] at r
  obtain ⟨m,e⟩ := balance_moment (M:=M) hν hg he hn p (b-a)
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [mul_comm,←NNReal.coe_sub hab,←e,←(restart_equilibrium hν hg he hn a).integral_comp
    m.integrable_sq.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (F b) (F a),c a,c b,r] with z hz ha hb h
  change (F b-F a : Lp ℝ 2 μ₀) z ^ 2=_
  rw [hz,Pi.sub_apply,ha,hb,h]
  rfl

theorem balance_pair (t : ℝ≥0) (f : Ω → ℝ) (hf : MemLp f 2 μ₀) :
    ⟪balanceVector hν hg he hn true t,hf.toLp f⟫_ℝ+
    ⟪balanceVector hν hg he hn false t,hf.toLp f⟫_ℝ=
      2*(∫ z, recordS t (X z)*f z ∂μ₀) := by
  have k (p : Bool) : ⟪balanceVector hν hg he hn p t,hf.toLp f⟫_ℝ=
      ∫ z, bathBalance ν g ε p t z*f z ∂μ₀ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(balance_moment (M:=M) hν hg he hn p t).1.coeFn_toLp,hf.coeFn_toLp]
      with z hz heq
    unfold balanceVector
    rw [hz,heq,mul_comm]
    rfl
  have m (p : Bool) : Integrable (fun z => bathBalance ν g ε p t z*f z) μ₀ :=
    (balance_moment hν hg he hn p t).1.integrable_mul hf
  rw [k,k,←integral_add (m true) (m false),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [bathBalance,if_true,Bool.false_eq_true,if_false]
  ring


end
end SlabHeat3D
