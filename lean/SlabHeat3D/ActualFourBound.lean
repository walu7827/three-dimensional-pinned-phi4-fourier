import SlabHeat3D.InsertionSquare
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M
variable {ν g ε : ℝ}
local notation "μ₀" => preparedLaw n M ν g ε

def actualFour (ν g ε : ℝ) (c : Field n M) (i j k l : I) (p : FourTimes) (z : Ω) :=
  sampleKernel c (actualField ν g ε z) (p.1,i) (p.2.1,j) (p.2.2.1,k) (p.2.2.2,l)

def beforeTime (p : FourTimes) (s : ℝ) :=
  p.1≤s ∧ p.2.1≤s ∧ p.2.2.1≤s ∧ p.2.2.2≤s

theorem track_before {s : ℝ} {p : FourTimes} (hp : p∈trackDomain s) : beforeTime p s := by
  obtain ⟨_,a,b,_,c,d⟩ := hp
  exact ⟨(a.trans b).le,b.le,(c.trans d).le,d.le⟩

def siteCost (ν c : ℝ) := (phaseFactor ν)^2+|c|

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem centered_site_bound (z : Ω) (i : I) (c : ℝ) {T : ℝ≥0} {u t : ℝ}
    (h : energyCeiling ν g ε T z u) (ht : t≤(T:ℝ)) :
    |actualField ν g ε z (t,i)^2-c|≤siteCost ν c*Real.exp (2*u) := by
  have a : (t.toNNReal:ℝ)∈Icc (0:ℝ) (T:ℝ) :=
    ⟨t.toNNReal.coe_nonneg,show t.toNNReal≤T from Real.toNNReal_le_iff_le_coe.mpr ht⟩
  have e := h.2 _ a
  simp only [microPath,Real.toNNReal_coe] at e
  have k : 0≤phaseFactor ν := by unfold phaseFactor; positivity
  have q : |actualField ν g ε z (t,i)|≤phaseFactor ν*Real.exp u :=
    (component_q_le (microPath ν g ε 0 z t) i).trans
      ((phase_factor_bound hν hg he _).trans (mul_le_mul_of_nonneg_left
        (e.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u))) k))
  have d := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [mul_pow,sq_abs] at d
  rw [siteCost,add_mul,two_mul,Real.exp_add,←sq]
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (sq_nonneg _)]
  refine add_le_add d (le_mul_of_one_le_right (abs_nonneg _) ?_)
  exact one_le_pow₀ (Real.one_le_exp h.1)

theorem actual_four_envelope (c : Field n M) (i j k l : I) (s : ℝ) :
    ∃ B : Ω → ℝ, Integrable B μ₀ ∧
      ∀ p, beforeTime p s → ∀ z, ‖actualFour ν g ε c i j k l p z‖≤B z := by
  obtain ⟨u,_,hu,m,e⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg he s.toNNReal
    (show (0:ℝ)<8 by norm_num)
  let C := fun d => siteCost ν (c d)
  refine ⟨_,m.const_mul (C i*C j*C k*C l),?_⟩
  intro p hp z
  have a : energyCeiling ν g ε s.toNNReal z (u z) := ⟨hu z,e z 0 (by norm_num)⟩
  have b (d : I) (t : ℝ) (h : t≤s) :=
    centered_site_bound hν hg he z d (c d) a (h.trans (Real.le_coe_toNNReal _))
  have w : Real.exp (8*u z)=Real.exp (2*u z)*Real.exp (2*u z)*Real.exp (2*u z)*Real.exp (2*u z) := by
    simp_rw [←Real.exp_add]
    congr 1
    ring
  simp only [actualFour,sampleKernel,centeredFour,Real.norm_eq_abs,abs_mul,w]
  calc
    _ ≤ ((C i*Real.exp (2*u z))*(C j*Real.exp (2*u z)))*
        (C k*Real.exp (2*u z))*(C l*Real.exp (2*u z)) := by
      have ci (d : I) : 0≤C d := by unfold C siteCost; positivity
      exact mul_le_mul (mul_le_mul (mul_le_mul (b i _ hp.1) (b j _ hp.2.1)
        (abs_nonneg _) (mul_nonneg (ci i) (Real.exp_pos _).le)) (b k _ hp.2.2.1)
        (abs_nonneg _) (by unfold C siteCost; positivity)) (b l _ hp.2.2.2)
        (abs_nonneg _) (by unfold C siteCost; positivity)
    _ = _ := by ring


end
end SlabHeat3D
