import SlabHeat3D.FourthTotal
import SlabHeat3D.MiddleReturnLimit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

/-- Only the harmonic sixth output of the original force, paired with
the true source. The frequency weights are already in A. -/
def sixthRead (V : Root) (ν ε T ξ : ℝ) (A : J → J → ℂ) :=
  sourceRead ν 1 ε T ξ (energyAppellTensor V (referenceGibbs V) (returnSixSlots V A T ξ))

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

local notation "C₀" => fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (a n) s

variable {B : ℝ}

variable (g : 𝓢(ℝ,ℂ))
variable {α δ : ℝ}
local notation "w" => wrappedWindow g
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput V (w n) (α*ε n^2) δ B η β l

local notation "N₀" => fun n : ℕ => (ε n:ℂ)^2*((n:ℂ)+1)

def sixthIntegrand (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then sixthRead (W n s) ν (ε n) (B*n) (η/n)
    (totalInput (W n s) (w n) (α*ε n^2) δ B η β l) else 0

def middleSixError (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (W n s) ν (ε n))-
      prescribedBathGap p ℓ α δ B-
      N₀ n*(∫ η,sixthIntegrand (m:=m) p a g α δ B β l n η)‖
  else 0

/-- Exact substitution at a fixed size. Integrability of the sixth
term follows by subtraction, before using any sixth-order estimate. -/
theorem sixth_substitution (hb : 0≤B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) {n : ℕ} (s : 3*ε n<ν^4) (hn : 0<n)
    (i : Integrable (boardRead (W n s) (C₀ n s) ν (ε n) B (F n (W n s) β l)))
    (j : Integrable (boardFourth (m:=m) p a B (fun k V => F k V β l) n)) :
    Integrable (sixthIntegrand (m:=m) p a g α δ B β l n) ∧
    middleSixError (m:=m) p a g α δ B β l n ≤
      middleReturnError (m:=m) p a g α δ B β l n+
      ‖N₀ n*(∫ η,boardFourth (m:=m) p a B (fun k V => F k V β l) n η)‖ := by
  let x := boardRead (W n s) (C₀ n s) ν (ε n) B (F n (W n s) β l)
  let y := boardFourth (m:=m) p a B (fun k V => F k V β l) n
  have e : sixthIntegrand (m:=m) p a g α δ B β l n=x-y := by
    funext η
    have f : ReturnInput (faceHessian (W n s) (η/n)) :=
      ⟨face_hessian_symmetric _ _,face_hessian_mirror p (a n) s _⟩
    have h : ReturnInput (F n (W n s) β l η) :=
      (f.scale _).add ((bulk_sum_sign p (a n) s (w n) β B η l).scale _)
    simp only [sixthIntegrand,x,y,Pi.sub_apply,boardRead,boardFourth,dif_pos s,sixthRead,
      fourth_read_split p (a n) s h hn (by positivity : 0≤B*n),add_sub_cancel_left]
  refine ⟨e.symm ▸ (show Integrable (x-y) from i.sub j),?_⟩
  have ix : Integrable x := i
  have iy : Integrable y := j
  rw [middleSixError,dif_pos s,middleReturnError,dif_pos s,e,integral_sub' ix iy,mul_sub,
    sub_sub_eq_add_sub]
  rw [add_sub_right_comm]
  exact norm_add_le _ _

end
end SlabHeat3D.EulerSum
