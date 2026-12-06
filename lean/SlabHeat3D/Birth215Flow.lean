import SlabHeat3D.Birth215Three
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "C₀" => (energyDriftMatrix W)ᵀ
variable {X : Type} [Fintype X]
local notation "Y" => X × J × J × J
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)

private theorem position215 (t : ℝ) (i : I) :
    U t *ᵥ energyPositionRow W⁻¹ i =
      NormedSpace.exp ((ε^2*t) • F) *ᵥ initialReading W t i := by
  have e : propMatrix192 W t * NormedSpace.exp ((ε^2*t) • F)=
      NormedSpace.exp ((ε^2*t) • F)*propMatrix192 W t := by
    rw [propMatrix192,coefficient_exp192]
    exact ((((board_comm214 p a s P Q).smul_right (ε^2*t)).smul_left t).exp_right.exp_left).eq
  have h : propMatrix192 W t *ᵥ energyPositionRow W⁻¹ i=initialReading W t i :=
    funext fun j => coefficient_entry_apply W t _ j
  dsimp only
  rw [split214 p a s,e,←Matrix.mulVec_mulVec,h]

/-- (167) on the three actual new position legs of (216), with
arbitrary square-integrable time-dependent complementary labels. -/
theorem birth215 (hr : 0<R) {C B : ℝ} (hc : 0≤C) (bp : 0≤B) (scale : ε^2*R≤B)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : X → I → ℝ → ℂ} (h : ∀ v i,MemLp (b v i) 2 μ) :
    let d := fun t i => U t *ᵥ energyPositionRow W⁻¹ i
    timeBound215 R (mixed215 b d d d)
      ((Real.exp (B*‖F‖))^3*Real.sqrt (12*(C*(1/ν^2)^2)*signalMass215 R b)) := by
  have w (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) : |ε^2*t|≤B := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) ht.1)]
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans scale
  have eq : mixed215 b (initialReading W) (initialReading W) (initialReading W)=
      (fun y : Y => threeSignal W (b y.1) y.2) := by
    funext y t
    simp only [mixed215,threeSignal,initialThree,Complex.ofReal_mul]
  have q := harmonic215 p a s hr hc decay h
  rw [←eq] at q
  dsimp only
  simp_rw [position215 p a s P Q]
  exact turn_three215 F (by fun_prop) bp w b (initialReading W) q

private theorem exp_op215 (D : G) : ‖NormedSpace.exp D‖≤Real.exp ‖D‖ := by
  apply le_of_tendsto_of_tendsto'
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) D).tendsto_sum_nat.norm
    (term_sum215 ‖D‖).tendsto_sum_nat
  intro N
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(m.factorial:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (pow_bound215 D m) (by positivity)

theorem flow_op215 {B t : ℝ} (ht : 0≤t) (b : ε^2*t≤B) :
    ‖U t‖≤Real.exp (B*‖F‖) := by
  have hc : ‖propMatrix192 W t‖≤1 :=
    op192 zero_le_one (coefficient_array_contract p zero_le_one a s ht)
  dsimp only
  rw [split214 p a s]
  refine (norm_mul_le _ _).trans ((mul_le_mul hc (exp_op215 ((ε^2*t) • F)) (norm_nonneg (NormedSpace.exp ((ε^2*t) • F))) zero_le_one).trans ?_)
  rw [one_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) ht)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end
end SlabHeat3D.EulerSum
