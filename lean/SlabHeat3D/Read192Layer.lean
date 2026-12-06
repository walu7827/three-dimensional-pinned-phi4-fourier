import SlabHeat3D.Read192Reduction
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

open MeasureTheory
variable {k : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
local notation "V" => slabVolume n M

variable {B C : ℝ} (hn : 0<n) (hb : 0<B) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum (hartreeEnergyRoot n M p zero_le_one a s)
      (hartreeEnergyRoot n M p zero_le_one a s)⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))

def growth192 (ν C B : ℝ) (j : ℕ) := (threeCost ν C*Real.sqrt (B+1))^j

theorem growth_nonneg192 (ν C B : ℝ) (j : ℕ) : 0≤growth192 ν C B j :=
  pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _

def before192 (B₀ : Mat) (b ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (t : Path191 (j+1)) :=
  let w : Path191 j × Fin (layerPred j+1) := t
  v191 B₀ b ξ x j w.1 ∘ slotPerm (Equiv.swap 0 w.2)

theorem incoming192 (B₀ : Mat) (b ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (t : Path191 (j+1))
    (sh : Sh) (e : MarkLayout (layerPred j+3) (layerPred j+1)) (c : Fin 2 → Bool) (u : ℝ) :
    size193 sh B₀ 0 e c (propagateSlots B₀ u (u191 B₀ b ξ x j t))=
    size193 sh B₀ 0 e c (propagateSlots B₀ u (rawRise B₀⁻¹ (before192 B₀ b ξ x j t))) := by
  have eq : u191 B₀ b ξ x j t=(-1:ℂ) • rawRise B₀⁻¹ (before192 B₀ b ξ x j t) := by
    simp [u191,rise191,before192]
  rw [eq,propagate_smul_slots,size193_smul,norm_neg,norm_one,one_mul]

include hn hb hc decay in
theorem previous_layer192 (ξ : ℝ) (x : ComplexSlots J 2) {A : ℝ} (ax : layerSize x≤A)
    (j : ℕ) (hj : 0<j) (t : Path191 (j+1)) :
    let X := before192 U B ξ x j t
    layerSize X≤growth192 ν C B j*A ∧
    ∀ d (g : MarkLayout (layerPred j+1) d) sh c,
      size193 sh U 0 g c X≤cost193 ν C B j*A/Real.sqrt n := by
  let w : Path191 j × Fin (layerPred j+1) := t
  let P := Equiv.swap 0 w.2
  let Y := v191 U B ξ x j w.1
  constructor
  · have eq : layerSize (before192 U B ξ x j t)=layerSize Y :=
      congrArg (fun r => Real.sqrt r/Real.sqrt V) ((slotPerm P).sum_comp (fun v => ‖Y v‖^2))
    rw [eq]
    exact (v191_bound p a s hn hb hc.le decay ξ x j w.1).trans
      (mul_le_mul_of_nonneg_left ax (growth_nonneg192 _ _ _ _))
  · intro d g sh c
    have h := (labelled193 p a s hn hb hc decay ξ x sh c j hj w.1 (g.trans P.symm)
      0 le_rfl (by simpa using elapsed193_le hb n j)).1
    simp only [delay193,add_zero,Real.one_rpow,mul_one] at h
    rw [le_div_iff₀ (by positivity : 0<Real.sqrt n),mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left ax (cost193_nonneg hc _ _ _))

end
end SlabHeat3D.EulerSum
