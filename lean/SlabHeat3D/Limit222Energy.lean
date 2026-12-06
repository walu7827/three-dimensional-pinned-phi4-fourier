import SlabHeat3D.Tail221Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {B : ℝ}
local notation "X" => ComplexSlots J (k+1)

variable {α ℓ : ℝ}
local notation "f₀" => (Nat.factorial (k+1):ℝ)

/-- The two finite-board integrals preceding R24 (222). Each derivative
is the time derivative of the same coefficient curve. -/
def mass222 (B α : ℝ) (x : ℝ → X) :=
  ∫ r in Icc (0:ℝ) B,Real.exp (-2*α*r)*
    (energy220 (x r) (x r)+energy220 (deriv x r) (deriv x r))

def norm222 (B α : ℝ) (x : ℝ → X) := Real.sqrt (mass222 B α x)

def loss222 (ν ℓ B α : ℝ) (x : ℝ → X) :=
  ∫ r in Icc (0:ℝ) B,ℓ*Real.exp (-2*α*r)*
    (energy220 (x r) (slots203 (x r) (lossBoard220 ν))+
     energy220 (deriv x r) (slots203 (deriv x r) (lossBoard220 ν)))

theorem mass_nonneg222 (B α : ℝ) (x : ℝ → X) : 0≤mass222 B α x := by
  apply integral_nonneg
  intro r
  simp only [Pi.zero_apply,energy_self220]
  positivity

theorem norm_sq222 (B α : ℝ) (x : ℝ → X) :
    norm222 B α x^2=mass222 B α x := Real.sq_sqrt (mass_nonneg222 ..)

theorem size_cont222 {x : ℝ → X} (c : Continuous x) :
    Continuous (fun r => layerSize (x r)) := by
  simp only [←pack_norm204]
  exact pack204.continuous.comp c |>.norm

theorem compare222 {x : ℝ → X} (cx : Continuous x) (cd : Continuous (deriv x))
    {y : ℝ → X} (cy : Continuous y) (ce : Continuous (deriv y))
    (ap : 0≤α) {d : ℝ} (dp : 0≤d)
    (h : ∀ r ∈ Icc (0:ℝ) B,layerSize (y r)≤d*layerSize (x r) ∧
      layerSize (deriv y r)≤d*layerSize (deriv x r)) :
    gradeH1218 B y≤Real.exp (α*B)*d*norm222 B α x := by
  let w := (Real.exp (α*B)*d)^2
  have cp : Continuous (fun r => Real.exp (-2*α*r)*
      (f₀*layerSize (x r)^2+f₀*layerSize (deriv x r)^2)) :=
    (by fun_prop : Continuous (fun r : ℝ => Real.exp (-2*α*r))).mul
      ((((size_cont222 cx).pow 2).const_mul _).add (((size_cont222 cd).pow 2).const_mul _))
  have cq := (((size_cont222 cy).pow 2).add ((size_cont222 ce).pow 2)).const_mul f₀
  rw [gradeH1218,norm222,←Real.sqrt_sq (show 0≤Real.exp (α*B)*d by positivity),
    ←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [mass222,energy_self220,←integral_const_mul]
  refine setIntegral_mono_on (cq.continuousOn.integrableOn_compact isCompact_Icc)
    ((cp.const_mul w).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
  intro r hr
  have e : 1≤Real.exp (α*B)^2*Real.exp (-2*α*r) := by
    rw [sq,←Real.exp_add,←Real.exp_add,Real.one_le_exp_iff]
    nlinarith [mul_le_mul_of_nonneg_left hr.2 ap]
  obtain ⟨u,v⟩ := h r hr
  calc
    _ ≤ f₀*((d*layerSize (x r))^2+(d*layerSize (deriv x r))^2) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (layer_size_nonneg _) u 2)
        (pow_le_pow_left₀ (layer_size_nonneg _) v 2)) (by positivity)
    _ ≤ _ := (le_mul_of_one_le_left (by positivity) e).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
