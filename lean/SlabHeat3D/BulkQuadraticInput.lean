import SlabHeat3D.IntegratedHessian
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ

/-- R13 (111) includes 1/n before integrating from zero to Bn. -/
def bulkTimeHessian (V : Mat) (H : Quad) (t : ℝ) (a b : J) :=
  (n:ℂ)⁻¹*transportedHessian V H t a b

def bulkHessian (V : Mat) (H : Quad) (B ξ : ℝ) :=
  integratedHessian (Ioc 0 (B*n)) (bulkTimeHessian V H) ξ

theorem bulk_time_cont (V : Mat) (H : Quad) (a b : J) :
    Continuous (fun t => bulkTimeHessian V H t a b) :=
  continuous_const.mul (transport_cont V H a b)

theorem bulk_time_integrable (V : Mat) (H : Quad) (B : ℝ) (a b : J) :
    IntegrableOn (fun t => bulkTimeHessian V H t a b) (Ioc 0 (B*n)) :=
  (bulk_time_cont V H a b).integrableOn_Ioc

theorem bulk_hessian_symmetric {H : Quad} (sym : ∀ a b,H a b=H b a)
    (V : Mat) (B ξ : ℝ) (a b : J) :
    bulkHessian V H B ξ a b=bulkHessian V H B ξ b a :=
  integrated_symmetric (fun t i j => congrArg ((n:ℂ)⁻¹ * ·) (transport_symmetric sym V t i j))
    (Ioc 0 (B*n)) ξ a b

include hn in
theorem bulk_hessian_bound {H : Quad} {B G : ℝ} (hb : 0≤B) (gp : 0≤G)
    (op : PairBound H G) (ξ : ℝ) : PairBound (bulkHessian U H B ξ) (B*G) := by
  intro x y
  let K := fun t a b => portPhase ξ t*bulkTimeHessian U H t a b
  have i (a b) : IntegrableOn (fun t => K t a b) (Ioc 0 (B*n)) :=
    ((phase_cont ξ).mul (bulk_time_cont U H a b)).integrableOn_Ioc
  have p (t : ℝ) (ht : 0≤t) :
      ‖cPair (K t) x y‖≤((n:ℝ)⁻¹*G)*cLength x*cLength y := by
    have h := input_pair_scale (input_pair_scale
      (transport_pair_bound hν hg he hs gp op ht) (n:ℂ)⁻¹) (portPhase ξ t) x y
    simpa only [port_phase_unit,one_mul,norm_inv,Complex.norm_natCast] using h
  unfold bulkHessian integratedHessian
  rw [input_pair_integral i]
  let c := ((n:ℝ)⁻¹*G)*cLength x*cLength y
  have q : ‖∫ t in Ioc 0 (B*n),cPair (K t) x y‖≤∫ _t in Ioc (0:ℝ) (B*n),c := by
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact p t ht.1.le
  apply q.trans_eq
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  unfold c
  field_simp

end
end SlabHeat3D
