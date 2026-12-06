import SlabHeat3D.Birth215Raw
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
local notation "Mat" => Matrix I I ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "C₀" => (energyDriftMatrix W)ᵀ
local notation "V" => slabVolume n M
variable {X : Type} [Fintype X]
variable (P Q : RealPoly211)
local notation "F" => board211 P Q C₀
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
variable {k : ℕ}
local notation "T" => ComplexSlots J (k+1)
local notation "E" => Real.exp

private theorem average215 (B : Mat) (D : G) {w : ℝ → ℝ} (cw : Continuous w)
    {x : ℝ → T} (cx : Continuous x) :
    (∫ t,w t • tensor214 (NormedSpace.exp (t • D)) (complexRaise B (x t)) ∂μ)=
      ((-((k:ℝ)+1):ℝ):ℂ) • symSlots
        (∫ t,w t • tensor214 (NormedSpace.exp (t • D)) (rawRise B (symSlots (x t))) ∂μ) := by
  let y := fun t => w t • tensor214 (NormedSpace.exp (t • D)) (rawRise B (symSlots (x t)))
  have c : Continuous y :=
    cw.smul (tensor_cont215 D (raw_cont215 B (symMap215.continuous.comp cx)))
  have h := (symMap215 (n:=n) (M:=M) (k:=k+3)).integral_comp_comm
    (show Integrable y μ from c.continuousOn.integrableOn_compact isCompact_Icc)
  change (∫ t,symSlots (y t) ∂μ)=symSlots (∫ t,y t ∂μ) at h
  rw [←h,←integral_smul]
  apply integral_congr_ae; filter_upwards with t
  rw [raise_average,tensor_smul215,tensor_symm215,smul_comm]
  congr 1
  exact (symMap215.restrictScalars ℝ).map_smul (w t) _ |>.symm

/-- The true rise costs the incoming degree, with both permutation
averages contractive. The datum may vary over the integration window. -/
theorem rise_bound215 (hr : 0<R) {C B D : ℝ} (hc : 0≤C) (bp : 0≤B) (scale : ε^2*R≤B)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℝ} (cw : Continuous w) {x : ℝ → T} (cx : Continuous x)
    (dp : 0≤D) (size : ∀ t ∈ Icc (0:ℝ) R,layerSize (x t)≤D) :
    layerSize (∫ t,w t • tensor214 (U t) (complexRaise W⁻¹ (x t)) ∂μ)≤
      ((k:ℝ)+1)*((E (B*‖F‖))^(k+3)*threeCost ν C*Real.sqrt (∫ t,w t^2 ∂μ)*D) := by
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  have g (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) : cLength (symSlots (x t))≤D*Real.sqrt V :=
    (div_le_iff₀ vp).mp ((sym_layer_size _).trans (size t ht))
  dsimp only
  rw [average215 W⁻¹ A cw cx,smul_layer_size,rise_multiplicity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sym_layer_size _).trans
  apply (div_le_iff₀ vp).mpr
  rw [mul_assoc _ D]
  exact raw_bound215 p a s P Q hr hc bp scale decay cw
    (show Continuous (fun t => symSlots (x t)) from symMap215.continuous.comp cx)
    (mul_nonneg dp vp.le) g

end
end SlabHeat3D.EulerSum
