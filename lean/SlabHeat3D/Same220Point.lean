import SlabHeat3D.Same220Comm
import SlabHeat3D.Same220Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+3)
local notation "G" => Matrix J J ℝ
variable {ν ε ℓ B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ
local notation "Z" => (Z206 (n:=n) (M:=M) ν)
local notation "N" => ((n:ℝ)*ε^2)
local notation "L" => ((k+3:ℕ):ℝ)
local notation "F" => read218 (k:=k) (M:=M) p a s B
local notation "H" => grade214 C (k+2)
local notation "A" => grade214 Z (k+2)
local notation "sm" => (ε*Real.exp (fullGradeExponent ν 1*(((k+5:ℕ):ℝ)+1)^4)≤1/10)
open Fin.CommRing

theorem point_same220 (P Q : RealPoly211) (x : X) {b g f u : ℝ}
    (gp : 0≤g) (fp : 0≤f) (z : ‖Z‖≤g) (d : ‖(periodic220 ν P Q : G)‖≤f)
    (hx : tensorEstimate201 W 0 x b)
    (e : layerSize (slots203 x (open220 W B P Q-periodic220 ν P Q+comm207 C Z))≤L*(3*u)) :
    layerSize (difference220 p a s ℓ B P Q x)≤
      N*(L*(3*u)+L*(g*((Real.sqrt n)⁻¹*b)))+|N-ℓ| *(L*(f*b)) := by
  have nh : 0≤N := by positivity
  have y := hx.2
  rw [zero_div,abs_zero,add_zero] at y
  have f₁ := (slots_size219 Z (harmonicAction W x)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul z y (layer_size_nonneg _) gp) (Nat.cast_nonneg _))
  have f₂ := (slots_size219 (periodic220 ν P Q) x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul d hx.1 (layer_size_nonneg _) fp) (Nat.cast_nonneg _))
  rw [split_same220,harmonic_grade219]
  refine (add_size202 _ _).trans (add_le_add ?_ ?_)
  · rw [real_size219 _ nh]
    exact mul_le_mul_of_nonneg_left ((add_size202 _ _).trans (add_le_add e f₁)) nh
  · rw [←Complex.coe_smul,smul_layer_size,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left f₂ (abs_nonneg _)

theorem paired_same220 (P Q : RealPoly211) (hn : 0<n) (hb : 0<B) (small : sm)
    (small' : ε*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10)
    {x v : ℝ → X} (cv : Continuous v) (dx : ∀ r,HasDerivAt x (v r) r)
    {D t : ℝ} (tp : 0≤t)
    (b : ∀ r ∈ Icc (0:ℝ) B,∀ y,y=x r ∨ y=v r →
      layerSize (A y)≤D ∧ layerSize (difference220 p a s ℓ B P Q y)≤t) :
    ‖N • F (grade214 (open220 W B P Q) (k+2) ∘ x)-
      ℓ • F (grade214 (periodic220 ν P Q) (k+2) ∘ x)‖≤
      readCost218 B k*t+N*rate213 ν B (k+1) (B*D^2) ε n := by
  let E := difference220 (k:=k) (n:=n) (M:=M) p a s ℓ B P Q
  have u := read_bound218 p a s hn hb.le small' tp (E.continuous.comp cv)
    (x:=E ∘ x) (fun r => E.hasFDerivAt.comp_hasDerivAt r (dx r))
    (fun r hr => ⟨(b r hr _ (Or.inl rfl)).2,(b r hr _ (Or.inr rfl)).2⟩)
  have w := weak_clock220 p a s hn hb small cv dx (D:=D)
    (fun r hr => ⟨(b r hr _ (Or.inl rfl)).1,(b r hr _ (Or.inr rfl)).1⟩)
  let R := clock_map220 p a s hn hb.le (continuous_iff_continuousAt.mpr (fun r => (dx r).continuousAt))
  have eq : N • R (grade214 (open220 W B P Q) (k+2))-
      ℓ • R (grade214 (periodic220 ν P Q) (k+2))=R E-N • R ((H).comp A) := by
    unfold E difference220
    rw [map_sub,map_smul,map_add,map_smul,smul_add]
    abel
  change ‖N • R (grade214 (open220 W B P Q) (k+2))-ℓ • R (grade214 (periodic220 ν P Q) (k+2))‖≤_
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add u ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left w (by positivity)

end
end SlabHeat3D.EulerSum
