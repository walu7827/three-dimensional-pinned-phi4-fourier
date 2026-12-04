import SlabHeat3D.OscillationInduction
import SlabHeat3D.OscillationAmplitude
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def oscRate (k : ℕ) (M t : ℝ) :=
  oscCost k*M^(1/(k:ℝ))*t^(-(1/(k:ℝ)))

theorem osc_rate_nonneg {M t : ℝ} (hm : 0<M) (ht : 0<t) (k : ℕ) :
    0≤oscRate k M t :=
  mul_nonneg (mul_nonneg (osc_cost_nonneg k) (by positivity)) (by positivity)

/-- A bound on all partial integrals, usable before the amplitude is known. -/
def PrimitiveBound (a b t K : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x) ∧
  ∀ y ∈ Icc a b, ‖∫ x in a..y, osc t f x‖≤K

theorem scaled_primitive {k : ℕ} (hk : 2≤k) {a b M t : ℝ} {f : ℝ → ℝ}
    (hm : 0<M) (ht : 0<t) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤M*|lineD k f x|) :
    PrimitiveBound a b t (oscRate k M t) f := by
  have kn : (k:ℝ)≠0 := by exact_mod_cast (by omega : k≠0)
  let d := (M/t)^(1/(k:ℝ))
  have hd : 0<d := by unfold d; positivity
  have eq : t*d^k=M := by
    unfold d
    rw [←Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ kn,Real.rpow_one]
    field_simp
  have cost : oscRate k M t=oscCost k*d := by
    unfold oscRate d
    rw [Real.div_rpow hm.le ht.le,Real.rpow_neg ht.le,div_eq_mul_inv (M^_),←mul_assoc]
  refine ⟨h,?_⟩
  intro y hy
  rw [cost]
  have sub := Icc_subset_Icc (le_refl a) hy.2
  exact osc_interval hk hy.1 hd ht (fun x hx => h x (sub hx))
    (fun x hx => by rw [eq]; exact l x (sub hx))

theorem weighted_oscillation {k : ℕ} (hk : 2≤k) {a b M t : ℝ} {f : ℝ → ℝ}
    (hab : a≤b) (hm : 0<M) (ht : 0<t) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤M*|lineD k f x|)
    {w : ℝ → ℂ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) :
    ‖∫ x in a..b, osc t f x*w x‖≤oscRate k M t*lineBudget a b w :=
  weight_primitive hab h hw (scaled_primitive hk hm ht h l).2

theorem weighted_first {a b t d : ℝ} {f : ℝ → ℝ} (hab : a≤b) (ht : 0<t)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤t*d*|deriv f x|)
    (nz : ∀ x ∈ Icc a b, deriv (deriv f) x≠0)
    {w : ℝ → ℂ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) :
    ‖∫ x in a..b, osc t f x*w x‖≤4*d*lineBudget a b w := by
  apply weight_primitive hab h hw
  intro y hy
  have sub := Icc_subset_Icc (le_refl a) hy.2
  exact first_oscillation hy.1 ht (fun x hx => h x (sub hx)) (fun x hx => l x (sub hx))
    (fun x hx => nz x (sub hx))

end Dispersion

end
end SlabHeat3D
