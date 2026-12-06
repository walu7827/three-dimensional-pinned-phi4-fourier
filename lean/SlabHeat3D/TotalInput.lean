import SlabHeat3D.CombinedRead
import SlabHeat3D.ProductDensity
import SlabHeat3D.PhysicalFaceWeak
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {ν ℓ T B : ℝ}

variable {n M : ℕ} [NeZero M] {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
local notation "Root" => Matrix (Site n M) (Site n M) ℝ
local notation "U" => hartreeEnergyRoot n M p zero_le_one he s
local notation "C₀" => hartreeProfile n M p zero_le_one he s

variable (u : Fin (n+1) → ℂ)
  (β : FixedProduct T → 𝓢(ℝ,ℂ))

def productInput (V : Root) (u : Fin (n+1) → ℂ) (B η : ℝ) (a : FixedProduct T) :=
  bulkHessian V (packetHessian u (parityPolynomial a.poly)) B (η/n)

def bulkSumInput (V : Root) (u : Fin (n+1) → ℂ) (B η : ℝ)
    (β : FixedProduct T → 𝓢(ℝ,ℂ)) (l : List (FixedProduct T)) :=
  (l.map fun a => β a η • productInput V u B η a).sum

/-- Fᵗᵒᵗ in R13 (119). N=n+1, and both summands have the same sign. -/
def totalInput (V : Root) (u : Fin (n+1) → ℂ) (z δ B η : ℝ)
    (β : FixedProduct T → 𝓢(ℝ,ℂ)) (l : List (FixedProduct T)) :=
  faceAngularDensity n z δ B η • faceHessian V (η/n) +
    ((n:ℂ)/(n+1)) • bulkSumInput V u B η β l

theorem product_input_sign (B η : ℝ) (a : FixedProduct T) :
    ReturnInput (productInput U u B η a) :=
  ⟨bulk_hessian_symmetric (packet_odd_symmetric _) _ _ _,polar_bulk_mirror p he s _ _ _ _⟩

theorem bulk_sum_sign (B η : ℝ) (l : List (FixedProduct T)) :
    ReturnInput (bulkSumInput U u B η β l) := by
  induction l with
  | nil => simpa [bulkSumInput] using (ReturnInput.zero (n:=n) (M:=M))
  | cons a l ih =>
    exact ((product_input_sign p he s u B η a).scale (β a η)).add ih

theorem total_input_projection (z δ B η : ℝ) (l : List (FixedProduct T)) :
    ReturnProjection U C₀ (totalInput U u z δ B η β l) (B*n) (η/n) := by
  have f : ReturnInput (faceHessian U (η/n)) :=
    ⟨face_hessian_symmetric _ _,face_hessian_mirror p he s _⟩
  have h : ReturnInput (totalInput U u z δ B η β l) :=
    (f.scale _).add ((bulk_sum_sign p he s u β B η l).scale _)
  exact return_split p he s h.1 h.2 _ _

def boardRead (V : Root) (c : Field n M) (ν e B : ℝ) (F : ℝ → Quad) (η : ℝ) :=
  projectedSourceRead V c ν e (B*n) (η/n) (F η)

local notation "read" => boardRead U C₀ ν e B
variable (hn : 0<n) (hb : 0≤B)

include hn hb in
theorem bulk_sum_read_cons (a : FixedProduct T) (l : List (FixedProduct T)) (η : ℝ) :
    read (fun t => bulkSumInput U u B t β (a::l)) η =
      β a η * read (fun t => productInput U u B t a) η +
      read (fun t => bulkSumInput U u B t β l) η := by
  have t := mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n)
  have h := product_input_sign (M:=M) p he s u B η a
  exact (return_read_add p he s hn t (η/n) (h.scale (β a η))
    (bulk_sum_sign p he s u β B η l)).trans
      (congrArg (· + _) (return_read_scale p he s hn t (η/n) h (β a η)))

include hn hb in
theorem total_input_read (z δ : ℝ) (l : List (FixedProduct T)) (η : ℝ) :
    read (fun t => totalInput U u z δ B t β l) η =
      faceAngularDensity n z δ B η * read (fun t => faceHessian U (t/n)) η +
      ((n:ℂ)/(n+1))*read (fun t => bulkSumInput U u B t β l) η := by
  have t := mul_nonneg hb (Nat.cast_nonneg (α:=ℝ) n)
  have f : ReturnInput (faceHessian U (η/n)) :=
    ⟨face_hessian_symmetric _ _,face_hessian_mirror p he s _⟩
  have b := bulk_sum_sign (M:=M) p he s u β B η l
  unfold boardRead totalInput
  rw [return_read_add p he s hn t _ (f.scale _) (b.scale _),
    return_read_scale p he s hn t _ f,return_read_scale p he s hn t _ b]

end
end SlabHeat3D
