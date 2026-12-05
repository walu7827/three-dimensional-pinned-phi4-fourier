import SlabHeat3D.FlightEquation
import SlabHeat3D.FlightLift
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

private theorem ghost_left (q p : ℝ → ℂ) (l : N) :
    q ((l.val:ℝ)-1)-leftTrace 1 (fun i : N => q i.val) l+
      (if l=0 then p l.val else 0)=if l=0 then ghostError n false q p else 0 := by
  induction l using Fin.cases with
  | zero => simp [leftTrace,ghostError,wallRow,waveSign]
  | succ i => simp [leftTrace]

private theorem ghost_right (q p : ℝ → ℂ) (l : N) :
    q ((l.val:ℝ)+1)-rightTrace 1 (fun i : N => q i.val) l+
      (if l=Fin.last n then p l.val else 0)=if l=Fin.last n then ghostError n true q p else 0 := by
  induction l using Fin.lastCases with
  | last => simp [rightTrace,ghostError,wallRow,waveSign]
  | cast i => simp [rightTrace]

/-- Restrict the full-line equation to the physical rows. The difference
of the Hartree potentials is taken on every row, including both faces. -/
theorem flight_layer_equation (ν ε c : ℝ) (v : N → ℝ) (k : Face M)
    (q p a : ℝ → ℂ)
    (h : ∀ r,a r+((normalBackground ν ε c k:ℂ)+2)*q r=q (r-1)+q (r+1)) (l : N) :
    a l.val+normalFriction l*p l.val+
      (normalModeMatrix ν 1 ε v k *ᵥ (fun i : N => q i.val)) l=
    ((3*ε*(v l-c):ℝ):ℂ)*q l.val+
      (if l=0 then ghostError n false q p else 0)+
      (if l=Fin.last n then ghostError n true q p else 0) := by
  have f : normalFriction l*p l.val=
      (if l=0 then p l.val else 0)+(if l=Fin.last n then p l.val else 0) := by
    unfold normalFriction
    split_ifs <;> push_cast <;> ring
  rw [f,normal_mode_action,normal_free_traces,transverse_symbol_cosine,
    ←ghost_left,←ghost_right]
  have e := h l.val
  unfold normalBackground at e
  push_cast at e ⊢
  linear_combination e

end
end SlabHeat3D
