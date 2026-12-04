import SlabHeat3D.PhysicalHeatResponse
import SlabHeat3D.ThermalRestart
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

def bathBalance (ν g ε : ℝ) (p : Bool) (t : ℝ≥0) (z : Ω) :=
  let q := recordQ ν g ε t (microPath ν g ε 0 z)
  let s := recordS t (microPath ν g ε 0 z)
  if p then q+s else s-q

theorem shifted_integral {E : Type*} {x y : ℝ → E} (s t : ℝ≥0)
    (h : ∀ r : ℝ, 0≤r → x (s+r)=y r) (f : E → ℝ) (c : Continuous (fun r => f (x r))) :
    (∫ r in (0:ℝ)..((s:ℝ)+t), f (x r))-(∫ r in (0:ℝ)..(s:ℝ), f (x r))=
      ∫ r in (0:ℝ)..(t:ℝ), f (y r) := by
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
    (c.intervalIntegrable (s:ℝ) ((s:ℝ)+t)),add_sub_cancel_left]
  have a := intervalIntegral.integral_comp_add_left (fun r => f (x r)) (s:ℝ) (a:=0) (b:=(t:ℝ))
  rw [add_zero] at a
  rw [←a]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.coe_nonneg]
  exact fun r hr => congrArg f (h r hr.1)

theorem shifted_record (s t : ℝ≥0) {x y : ℝ → Phase n M} (c : Continuous x)
    (h : ∀ r : ℝ, 0≤r → x (s+r)=y r) :
    recordQ ν g ε ((s:ℝ)+t) x-recordQ ν g ε s x=recordQ ν g ε t y ∧
    recordS ((s:ℝ)+t) x-recordS s x=recordS t y := by
  refine ⟨?_,shifted_integral s t h (fun v => sigma v.2) (sigma_phase_continuous.comp c)⟩
  have k (i : BathPort M) :
      faceRecordHeat ν g ε ((s:ℝ)+t) x i-faceRecordHeat ν g ε s x i=
      faceRecordHeat ν g ε t y i := by
    have p : Continuous (portP (n:=n) i) := (continuous_apply _).comp continuous_snd
    have a := shifted_integral s t h (fun v => portP i v*portGrad ν g ε i v)
      ((p.mul (portGrad_continuous ν g ε i)).comp c)
    have b := h 0 le_rfl
    rw [add_zero] at b
    unfold faceRecordHeat
    rw [←a,←b,←h _ t.coe_nonneg]
    ring
  unfold recordQ signedFaceSum
  simp_rw [←k,Finset.sum_sub_distrib]
  ring

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem restart_equilibrium (s : ℝ≥0) :
    HasLaw (fun z => (preparedState ν g ε 0 s z,futureBath s z)) μ₀ μ₀ := by
  have a := physical_restart_product (n:=n) (M:=M) hν hg he s
    ((preparedState_progMeasurable hν hg he 0).stronglyAdapted.adapted s)
  rw [(preparedState_equilibrium_law hn hν hg he s).map_eq] at a
  exact a

omit hn in
theorem balance_restart (p : Bool) (s t : ℝ≥0) :
    ∀ᵐ z ∂μ₀, bathBalance ν g ε p (s+t) z-bathBalance ν g ε p s z=
      bathBalance ν g ε p t (preparedState ν g ε 0 s z,futureBath s z) := by
  filter_upwards [physical_path_restart hν hg he s 0] with z hz
  have h : ∀ r : ℝ, 0≤r → X z (s+r)=X (preparedState ν g ε 0 s z,futureBath s z) r := by
    intro r hr
    unfold microPath
    rw [show ((s:ℝ)+r).toNNReal=s+r.toNNReal by
      apply NNReal.eq
      simp [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr),Real.coe_toNNReal _ hr] ]
    exact hz _
  obtain ⟨a,b⟩ := shifted_record (ν:=ν) (g:=g) (ε:=ε) s t (x:=X z)
    ((preparedState_continuous hν hg he 0 z).comp continuous_real_toNNReal) h
  unfold bathBalance
  simp only [NNReal.coe_add,←a,←b]
  split <;> ring


end
end SlabHeat3D
