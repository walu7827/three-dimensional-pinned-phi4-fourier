import SlabHeat3D.Transfer223Integral
import SlabHeat3D.Transfer223Time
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
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
theorem limit223 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (lp : 0<ℓ) (ap : 0≤α) (i : ℕ) :
    let Z := path222 p a l P Q K y w
    Tendsto (fun n => transfer223 (root222 p a n) (ε n) B α (Z n i) (Z n (i+1))-
      loss222 ν ℓ B α (Z n i)) atTop (𝓝 0) := by
  intro Z
  rw [Metric.tendsto_nhds]
  intro t tp
  let d := t/(4*B)
  have dp : 0<d := by unfold d; positivity
  have small : (d+d)*B<t := by
    unfold d
    field_simp
    linarith
  filter_upwards [time223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp i dp] with n h
  have c (j : ℕ) : Continuous (Z n j) :=
    state_cont214 _ _ _ _ _ _ cw.continuous j
  have cd (j : ℕ) : Continuous (deriv (Z n j)) := by
    dsimp only [Z]
    rw [path_deriv223 p a l P Q K y w cw sw]
    exact state_cont214 _ _ _ _ _ _ (cw.continuous_deriv (by simp)) j
  rw [Real.dist_eq,sub_zero]
  exact (integral223 _ hb.le ap (c i) (cd i) (c (i+1)) (cd (i+1)) h).trans_lt small

end
end SlabHeat3D.EulerSum
