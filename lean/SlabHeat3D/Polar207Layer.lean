import SlabHeat3D.Polar207Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ε B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Y" => fun η x j => layerY U (growingWindows B n) (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) x (j+1)
local notation "E" => localMatrix203 U B-D206 ν
local notation "V" => fun η x j => Subtype.val (slabV195 U B (η/n) x j)

/-- The exact correction to the last term of paired203 at layer j+1. -/
def correction207 (B η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  (ε:ℂ)^(j+1)*sourceRead ν 1 ε (B*n) (η/n)
    (physicalGrade p zero_le_one a U (slots203 (layerY U (growingWindows B n)
      (paperWeights (growingWindows B n) (fun _ => 1) (η/n)) x (j+1)) (localMatrix203 U B-D206 ν)))

theorem correction_integrable207 (hn : 0<n) (hb : 0≤B) (x : ℝ → ComplexSlots J 2)
    (hx : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v)) (j : ℕ) :
    Integrable (fun η => correction207 p a s B η (x η) j) := by
  have h := late_iterates U (growingWindows B n) (memLp_const (1:ℂ)) hx (j+1)
  have r (u) : LatePhaseZero (fun _ => 1) n (B*n)
      (fun η => slots203 (Y η (x η) j) E u) :=
    late_linear h ((LinearMap.proj u).comp (slotsMap203 E))
  have i := (late_physical_read p zero_le_one a hn s (mul_nonneg hb (Nat.cast_nonneg n))
    (x:=fun η => slots203 (Y η (x η) j) E) r).integrable
  simp only [one_mul] at i
  exact i.const_mul _

theorem correction_eq207 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :
    correction207 p a s B η x j=
      ((ε:ℂ)*(Real.sqrt n:ℂ))^(j+1)*
        ∑ h : Fin (layerPred j+3),bracket196 p a s B η (leg194 E h (V η x j)) := by
  let f := grade200 (M:=M) (k:=layerPred j+2) p a s hn (mul_nonneg hb (Nat.cast_nonneg n)) (η/n)
  simp_rw [bracket_grade207 p a s hn hb]
  change (ε:ℂ)^(j+1)*f (slotsMap203 E (Y η x j))=
    _*∑ h : Fin (layerPred j+3),f (leg194 E h (V η x j))
  rw [←map_sum]
  change (ε:ℂ)^(j+1)*f (slotsMap203 E (Y η x j))=
    ((ε:ℂ)*(Real.sqrt n:ℂ))^(j+1)*f (slotsMap203 E (((Real.sqrt n:ℂ)⁻¹)^(j+1) • Y η x j))
  rw [map_smul,map_smul,smul_eq_mul,mul_pow,inv_pow]
  have r : (Real.sqrt n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [←mul_assoc,mul_assoc ((ε:ℂ)^(j+1)),mul_inv_cancel₀ (pow_ne_zero _ r),mul_one]

theorem correction_bound207 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ)
    {H d : ℝ} (v : ε*Real.sqrt n≤H)
    (u : ∀ h : Fin (layerPred j+3),‖bracket196 p a s B η (leg194 E h (V η x j))‖≤d) :
    ‖correction207 p a s B η x j‖≤H^(j+1)*((layerPred j+3:ℕ):ℝ)*d := by
  rw [correction_eq207 p a s hn hb,norm_mul,norm_pow,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  have q := mul_nonneg a (Real.sqrt_nonneg (n:ℝ))
  refine mul_le_mul (pow_le_pow_left₀ q v _) ((norm_sum_le _ _).trans ?_)
    (norm_nonneg _) (pow_nonneg (q.trans v) _)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=Finset.univ) (fun h _ => u h)

end
end SlabHeat3D.EulerSum
