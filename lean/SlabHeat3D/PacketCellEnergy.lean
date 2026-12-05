import SlabHeat3D.PacketCell
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open scoped Interval

def unitMean (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1,f x

@[fun_prop] theorem unit_mean_cont {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => unitMean (f x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

theorem mesh_family_energy {d : ℕ} [NeZero d] {I : Type*} [Fintype I]
    (f : I → ℝ → ℂ) (hf : ∀ i,Continuous (f i)) {q : ℝ → ℝ} (hq : Continuous q)
    (h : ∀ x,(∑ i,‖f i x‖^2)≤q x) :
    (∑ j : Fin d,∑ i,‖meshMean j (f i)‖^2)≤(d:ℝ)*unitMean q := by
  rw [sum_comm]
  apply (sum_le_sum fun i _ => mesh_energy (d:=d) (hf i)).trans
  rw [←mul_sum,←intervalIntegral.integral_finset_sum
    (fun i _ => ((hf i).norm.pow 2).intervalIntegrable (μ:=volume) 0 1)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuous_finset_sum _ fun i _ => (hf i).norm.pow 2).intervalIntegrable _ _)
    (hq.intervalIntegrable _ _) (fun x _ => h x)

def cubeEnergy (f : ℝ × ℝ × ℝ → ℂ) :=
  unitMean fun x => unitMean fun y => unitMean fun z => ‖f (x,y,z)‖^2

def cubeSample {d m : ℕ} (i : Fin d) (j l : Fin m) (f : ℝ × ℝ × ℝ → ℂ) :=
  meshMean i fun x => meshMean j fun y => meshMean l fun z => f (x,y,z)

theorem cube_sample_energy (d m : ℕ) [NeZero d] [NeZero m] {f : ℝ × ℝ × ℝ → ℂ}
    (hf : Continuous f) :
    (∑ i : Fin d,∑ j : Fin m,∑ l : Fin m,‖cubeSample i j l f‖^2)≤
      (d:ℝ)*m^2*cubeEnergy f := by
  let a := fun (x y : ℝ) => unitMean fun z => ‖f (x,y,z)‖^2
  let b := fun x => unitMean (a x)
  have h (x : ℝ) : (∑ j : Fin m,∑ l : Fin m,
      ‖meshMean j (fun y => meshMean l (fun z => f (x,y,z)))‖^2)≤(m:ℝ)^2*b x := by
    have t := mesh_family_energy (d:=m)
      (fun (l : Fin m) y => meshMean l (fun z => f (x,y,z))) (by intro l; fun_prop)
      (q:=fun y => (m:ℝ)*a x y) (by unfold a; fun_prop)
      (fun y => mesh_energy (by fun_prop : Continuous (fun z => f (x,y,z))))
    unfold b unitMean at *
    rw [intervalIntegral.integral_const_mul,←mul_assoc,←sq] at t
    exact t
  have t := mesh_family_energy (d:=d)
    (fun (p : Fin m × Fin m) x => meshMean p.1 (fun y => meshMean p.2 (fun z => f (x,y,z))))
    (by intro p; fun_prop) (q:=fun x => (m:ℝ)^2*b x) (by unfold b a; fun_prop)
    (fun x => by rw [Fintype.sum_prod_type]; exact h x)
  simp_rw [Fintype.sum_prod_type] at t
  unfold unitMean at t
  rw [intervalIntegral.integral_const_mul,←mul_assoc] at t
  exact t

end
end SlabHeat3D
