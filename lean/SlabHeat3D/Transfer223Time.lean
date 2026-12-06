import SlabHeat3D.Transfer223Point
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

/-- The derivative is taken on the original trajectory from (214). -/
theorem path_deriv223 (l : ℕ) (P Q : RealPoly211) (K : ℕ)
    (y : ∀ n,X n l) (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (n i : ℕ) :
    deriv (path222 p a l P Q K y w n i)=path222 p a l P Q K y (deriv w) n i :=
  funext fun r => (state_deriv218 (root222 p a n) (ε n) P Q K (start214 (l:=l) (y n))
    cw sw i r).deriv

include scale hd aspect in
/-- R24 (223), both equalities uniformly in time at every fixed layer.
The two tests use the very same input and cutoff. -/
theorem time223 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (lp : 0<ℓ) (i : ℕ) {t : ℝ} (tp : 0<t) :
    ∀ᶠ n in atTop,∀ r ∈ Icc (0:ℝ) B,
      let Z := path222 p a l P Q K y w n
      row223 (root222 p a n) (ε n) ν ℓ B t (Z i r) (Z (i+1) r) ∧
      row223 (root222 p a n) (ε n) ν ℓ B t (deriv (Z i) r) (deriv (Z (i+1)) r) := by
  have cd := (contDiff_infty_iff_deriv.mp cw).2
  have sd := tsupport_deriv_subset.trans sw
  filter_upwards [point223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp i tp,
    point223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w) cd sd K y hy lp i tp]
    with n v d
  intro r hr Z
  refine ⟨v r hr,?_⟩
  dsimp only [Z]
  rw [path_deriv223 p a l P Q K y w cw sw,path_deriv223 p a l P Q K y w cw sw]
  exact d r hr

end
end SlabHeat3D.EulerSum
