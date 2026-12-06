import SlabHeat3D.Join199Initial
import SlabHeat3D.Slice194Result
import SlabHeat3D.Down195Physical
import SlabHeat3D.Matrix197Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix I I ℝ

variable {B : ℝ}
local notation "O" => physicalGrade p zero_le_one a U
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

/-- Orthogonal projection depends only on the symmetric part of a coefficient. -/
theorem grade_sym199 (x : ComplexSlots J (k+1)) : O (symSlots x)=O x := by
  have t : energyTop U (symSlots x)=energyTop U x := by
    funext y
    apply Complex.ext
    · change (Complex.re ∘ energyTop U (symSlots x)) y=(Complex.re ∘ energyTop U x) y
      rw [(top_parts _ _).1,(top_parts _ _).1,(sym_slots_parts _).1]
      exact slot_eval_sym _ _
    · change (Complex.im ∘ energyTop U (symSlots x)) y=(Complex.im ∘ energyTop U x) y
      rw [(top_parts _ _).2,(top_parts _ _).2,(sym_slots_parts _).2]
      exact slot_eval_sym _ _
  apply physical_grade_eq
  unfold IsGibbsGrade
  rw [t]
  exact physical_grade_spec _ _ _ _ _

theorem read_bound199 (hn : 0<n) (hb : 0≤B) (η : ℝ)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((k+1:ℕ):ℝ)+1)^4)≤1/10)
    (x : ComplexSlots J (k+1)) :
    ‖S₀ η (O x)‖≤readCost196 B (k+1)*layerSize x := by
  obtain ⟨f,u⟩ := linear196 (k:=k) (M:=M) p a s hn hb η sm
  rw [←grade_sym199 p a s x]
  exact (congrArg norm (u x).1).le.trans (u x).2

theorem real_action199 {f : Phase n M → ℂ} (h : Function.HasTemperateGrowth f) (r : ℝ) :
    equilibriumAction ν 1 ε ((r:ℂ) • f)=(r:ℂ) • equilibriumAction ν 1 ε f := by
  funext x
  have e {v : Phase n M → ℝ} (hv : Function.HasTemperateGrowth v) :
      generator ν 1 ε 0 (fun y => r*v y) x=r*generator ν 1 ε 0 v x := by
    simpa using trial_sum_generator ν 1 ε 0 (univ : Finset Unit) (fun _ => r)
      (a:=fun _ => v) (fun _ => hv) x
  have u := e (Complex.reCLM.hasTemperateGrowth.comp h)
  have v := e (Complex.imCLM.hasTemperateGrowth.comp h)
  simp only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply] at u v
  simp only [equilibriumAction,Function.comp_def,Pi.smul_apply,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,u,v,Complex.ofReal_mul]
  ring

def shiftMap199 (A : Matrix J J ℝ) (D : Mat) :
    ComplexSlots J (k+1) →ₗ[ℂ] ComplexSlots J (k+1) where
  toFun := massShift194 A D
  map_add' x y := by
    funext v
    simp only [massShift194,Pi.neg_apply,sum_apply,leg194,Pi.add_apply,mul_add,sum_add_distrib,neg_add]
  map_smul' c x := by
    funext v
    simp only [massShift194,Pi.neg_apply,sum_apply,leg194,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_neg,mul_sum,mul_left_comm c]

end
end SlabHeat3D.EulerSum
