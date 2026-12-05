import SlabHeat3D.PhysicalImpact
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- R6 (45), with zero-based index i=j-1. q is the record parameter τ. -/
def impactFactor (d X ℓ k l q : ℝ) (s : Bool) (i : ℕ) :=
  impactSign (imageWall (firstWall s k) i)*portPhase (l/q) (ℓ*impactTime d X s k i)

def impactTerm (d X ℓ k l q : ℝ) (s : Bool) (i : ℕ) : ℂ :=
  impactFactor d X ℓ k l q s i*
    (((1-wallReflectivity d k)*wallReflectivity d k^i/2:ℝ):ℂ)

/-- The Fourier integral of the atomic signed measure in (45). -/
def impactSymbol (d X ℓ k l q : ℝ) (s : Bool) :=
  ∑' i,impactTerm d X ℓ k l q s i

theorem impact_factor_norm (d X ℓ k l q : ℝ) (s : Bool) (i : ℕ) :
    ‖impactFactor d X ℓ k l q s i‖=1 := by
  rw [impactFactor,norm_mul,port_phase_unit,mul_one,impactSign]
  split <;> simp

theorem wall_reflectivity_nonneg (d k : ℝ) : 0≤wallReflectivity d k := by
  rw [←wall_amplitude_power d false k]
  exact sq_nonneg _

theorem impact_partial_limit {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (X ℓ l q : ℝ) (s : Bool) :
    Tendsto (fun J => ∑ i ∈ Finset.range J,impactTerm d X ℓ k l q s i)
      atTop (𝓝 (impactSymbol d X ℓ k l q s)) := by
  have a := wall_reflectivity_nonneg d k
  have b := wall_reflectivity_lt_one hd hk
  have h : Summable (impactTerm d X ℓ k l q s) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one a b).mul_left ((1-wallReflectivity d k)/2))
    intro i
    rw [impactTerm,norm_mul,impact_factor_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr b.le) (pow_nonneg a _)) (by norm_num))]
    exact le_of_eq (by ring)
  exact h.hasSum.tendsto_sum_nat

theorem impact_stop_exists {d X k : ℝ} (hd : 0<d) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hk : Real.sin k≠0) (s : Bool) {J : ℕ} (hj : 0<J) :
    ∃ T : ℝ,0≤T ∧ rayGap d X T s k J ∈ Set.Ioo (0:ℝ) 1 := by
  have a : 0<firstSpan (firstWall s k) X := by unfold firstSpan; split <;> linarith [hx.1,hx.2]
  have b : (1:ℝ)≤J := by exact_mod_cast hj
  have c := normal_travel_pos hd hk
  refine ⟨(firstSpan (firstWall s k) X+J-1/2)/normalTravel d k,
    div_nonneg (by linarith) c.le,?_⟩
  rw [rayGap,mul_div_cancel₀ _ c.ne']
  constructor <;> linarith

end
end SlabHeat3D
