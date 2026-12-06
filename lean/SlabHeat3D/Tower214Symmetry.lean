import SlabHeat3D.Tower214Micro
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "A" => drift214 U ε P Q
local notation "Z" => state214 U ε P Q K H g
local notation "D" => fun i => generator214 l K i A

theorem tensor_sym214 {j : ℕ} (L : G) {x : ComplexSlots J j}
    (h : x ∈ symmetricTensors J j) : tensor214 L x ∈ symmetricTensors J j := by
  intro p a
  unfold tensor214
  rw [←(slotPerm p).sum_comp (fun b => (tensorEntry L (slotPerm p a) b:ℂ)*x b)]
  apply sum_congr rfl; intro b _
  have e : tensorEntry L (slotPerm p a) (slotPerm p b)=tensorEntry L a b :=
    Equiv.prod_comp p (fun i => L (a i) (b i))
  rw [e,h p]

theorem grade_sym214 {j : ℕ} (L : G) {x : ComplexSlots J (j+1)}
    (h : x ∈ symmetricTensors J (j+1)) : slots203 x L ∈ symmetricTensors J (j+1) := by
  intro p a
  have e := hasDerivAt_pi.mp (tensor_derivative214 L x 0)
  rw [tensor_zero214] at e
  have w : (fun t : ℝ => tensor214 (NormedSpace.exp (t • L)) x (slotPerm p a))=
      (fun t : ℝ => tensor214 (NormedSpace.exp (t • L)) x a) :=
    funext fun t => tensor_sym214 _ h p a
  have d := e (slotPerm p a)
  rw [w] at d
  exact d.unique (e a)

theorem state_sym214 (c : Continuous g) (h : H ∈ symmetricTensors J (2*l+4))
    (i : ℕ) (r : ℝ) : Z i r ∈ symmetricTensors J (2*(l+i)+4) := by
  let f := slotDrive U⁻¹ ε D (fun t => g t • H)
  have cf := slot_drive_cont U⁻¹ ε D (fun t => g t • H) (c.smul continuous_const)
  have d (t : ℝ) : f i t ∈ symmetricTensors J (2*(l+i)+4) := by
    cases i with
    | zero => exact Submodule.smul_mem _ _ h
    | succ i =>
      intro p a
      change ((n:ℝ)*ε) • complexRaise U⁻¹ (Z i t) (slotPerm p a)=
        ((n:ℝ)*ε) • complexRaise U⁻¹ (Z i t) a
      simp only [complexRaise,slot_raise_symmetric U⁻¹ _ p a]
  let y := fun t => linearProp (D i) (r-t) (f i t)
  have cy : Continuous y :=
    ((linear_prop_continuous (D i)).comp (continuous_const.sub continuous_id')).clm_apply (cf i)
  have sy (t : ℝ) : y t ∈ symmetricTensors J (2*(l+i)+4) := by
    dsimp only [y]
    rw [evolution214]
    intro p a
    exact congrArg (fun u : ℂ => Real.exp (-damping214 l K i*(r-t)) • u)
      (tensor_sym214 _ (d t) p a)
  intro p a
  let ev := fun b : Fin (2*(l+i)+4) → J =>
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℂ) b
  change ev (slotPerm p a) (∫ t in (0:ℝ)..r,y t)=ev a (∫ t in (0:ℝ)..r,y t)
  rw [←(ev _).intervalIntegral_comp_comm (cy.intervalIntegrable 0 r),
    ←(ev _).intervalIntegral_comp_comm (cy.intervalIntegrable 0 r)]
  exact intervalIntegral.integral_congr fun t _ => sy t p a

end
end SlabHeat3D.EulerSum
