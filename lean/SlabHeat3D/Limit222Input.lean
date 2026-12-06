import SlabHeat3D.Limit222Summable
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
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

/-- Totalize the sequence for limsup and subsequences. The smallness
condition holds eventually. Values on the discarded prefix are immaterial. -/
def root222 (n : ℕ) : Matrix (Site n (m n)) (Site n (m n)) ℝ := by
  classical
  exact if s : 3*ε n<ν^4 then W n s else 0

theorem root_eq222 (n : ℕ) (s : 3*ε n<ν^4) : root222 (m:=m) p a n=W n s := by
  simp [root222,s]

/-- An arbitrary sequence of actual inputs to (211). All the choices,
including frequency, may depend on the board. -/
def inputs222 (B : ℝ) (g : 𝓢(ℝ,ℂ)) (u : FixedProduct (ℓ*B)) (l : ℕ)
    (P₀ Q₀ : RealPoly211) (y : ∀ n,X n l) : Prop :=
  ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∃ η : ℝ,∃ f,
    (f=faceHessian (W n s) (η/n) ∨
      f=productInput (W n s) (wrappedWindow g n) B η u) ∧
    ∃ x,(x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
      x=phaseV211 (W n s) B (η/n) (halfSlots f) l) ∧
    (y n=x ∨ y n=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ))

def target222 (B : ℝ) (l : ℕ) (y : ∀ n,X n l) (w : ℝ → ℂ) (n : ℕ) :=
  ‖slabRead ν 1 (ε n) B (fun r =>
    complexObservable p zero_le_one (a n) (root222 (m:=m) p a n) (w r • y n))‖

def path222 (l : ℕ) (P Q : RealPoly211) (K : ℕ) (y : ∀ n,X n l)
    (w : ℝ → ℂ) (n i : ℕ) :=
  state214 (root222 (m:=m) p a n) (ε n) P Q K (start214 (l:=l) (y n)) w i

def term222 (B : ℝ) (l : ℕ) (P Q : RealPoly211) (K : ℕ) (y : ∀ n,X n l)
    (w : ℝ → ℂ) (cw : Continuous w) (n i : ℕ) : ℂ := by
  classical
  exact if s : 3*ε n<ν^4 then
    let H := start214 (l:=l) (y n)
    slabRead ν 1 (ε n) B (same221 p (a n) s B P Q K H w cw i-
      down221 p (a n) s B P Q K H w cw (i+1))
  else 0

end
end SlabHeat3D.EulerSum
