import SlabHeat3D.PhysicalContourBounds
namespace SlabHeat3D
open Matrix Complex Finset
open scoped Matrix BigOperators
noncomputable section

theorem factored_round_trip {D A B ρ : ℂ} {n : ℕ} (hρ : ρ≠0) (hA : A≠0)
    (eq : D*(ρ*(1-ρ^2))=A^2*(ρ⁻¹)^n-B^2*ρ^n) :
    D*(ρ*(1-ρ^2)*ρ^n)=A^2*(1-(B/A)^2*ρ^(2*n)) := by
  have inv : (ρ⁻¹)^n*ρ^n=1 := by rw [←mul_pow,inv_mul_cancel₀ hρ,one_pow]
  calc
    _ = (A^2*(ρ⁻¹)^n-B^2*ρ^n)*ρ^n := by rw [←eq]; ring
    _ = A^2-B^2*ρ^(2*n) := by rw [sub_mul,mul_assoc,inv,mul_one,mul_assoc,←pow_add,show n+n=2*n by omega]
    _ = _ := by field_simp [hA]

theorem scaled_cofactor_identity (ρ : ℂ) (u : ℕ → ℂ) {n : ℕ} (i j : Fin (n+1)) :
    let l := min i.val j.val
    let r := max i.val j.val
    ρ^(r-l)*scaledTransfer ρ u l*scaledTransfer ρ u (n-r)=ρ^n*(u (l+1)*u (n-r+1)) := by
  intro l r
  have h : r-l+l+(n-r)=n := by dsimp only [r,l]; have := i.isLt; have := j.isLt; omega
  calc
    _ = (ρ^(r-l)*ρ^l*ρ^(n-r))*(u (l+1)*u (n-r+1)) := by unfold scaledTransfer; ring
    _ = _ := by rw [←pow_add,←pow_add,h]

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)
def slabModePencil (n M : ℕ) [NeZero M] (k : Face M) (z : ℂ) :=
  wavePencil (normalModeMatrix ν 1 ε (cutoffLayers n M hν hg hε hs (n/5)) k) normalFriction z

def slabNumerator (n M : ℕ) [NeZero M] (k : Face M) (z ρ : ℂ) (i j : Fin (n+1)) :=
  let l := min i.val j.val
  let r := max i.val j.val
  let u := slabTransfer hν hε hs n M k z
  ρ*(1-ρ^2)*(ρ^(r-l)*scaledTransfer ρ u l*scaledTransfer ρ u (n-r))/(slabFaceA hν hε hs n M k z ρ)^2

def finiteMirrorGreen (n M : ℕ) [NeZero M] (k : Face M) (z ρ : ℂ) (i j : Fin (n+1)) (J : ℕ) :=
  slabNumerator hν hε hs n M k z ρ i j * ∑ p ∈ range J,(slabRoundTrip hν hε hs n M k z ρ)^p

/-- Includes the negative-real-part contour. W invertible is a conclusion. -/
theorem physical_mirror_kernel {n M : ℕ} [NeZero M] (hn : 0<n) (k : Face M) (z ρ : ℂ)
    (hρ : ρ≠0) (rel : bulkRelation (slabBulkMass hν hε hs n M k) z ρ)
    (hA : slabFaceA hν hε hs n M k z ρ≠0) (hQ : 1-slabRoundTrip hν hε hs n M k z ρ≠0) :
    let W := slabModePencil hν hε hs n M k z
    IsUnit W ∧ ∀ i j,W⁻¹ i j=slabNumerator hν hε hs n M k z ρ i j*(1-slabRoundTrip hν hε hs n M k z ρ)⁻¹ := by
  intro W
  let v := cutoffLayers n M hν hg hε hs (n/5)
  let a := normalCoefficient ν ε v k z
  let D := transferDenominator a (1-z) n
  let A := slabFaceA hν hε hs n M k z ρ
  let Q := slabRoundTrip hν hε hs n M k z ρ
  have eq : D*(ρ*(1-ρ^2)*ρ^n)=A^2*(1-Q) :=
    factored_round_trip hρ hA (physical_wronskian_identity hν hε hs hn k z ρ hρ rel)
  have hD : D≠0 := by
    intro t; rw [t,zero_mul] at eq; exact mul_ne_zero (pow_ne_zero 2 hA) hQ eq.symm
  have hm : ∀ l,v l.rev=v l := physical_cutoff_layers_mirror hν hg hε hs _
  have row (s : Fin (n+1) → ℂ) (l : Fin (n+1)) : (W *ᵥ s) l=a l.val*s l-leftTrace (1-z) s l-rightTrace (1-z) s l := by
    change (wavePencil (normalModeMatrix ν 1 ε v k) normalFriction z *ᵥ s) l=_
    rw [damped_normal_stencil]; simp [a,normalCoefficient,Nat.le_of_lt_succ l.isLt]
  have co := transfer_cofactor_equation a (1-z) (fun _ h => normal_coefficient_mirror ν ε v hm k z h) row
  have right : W*(D⁻¹ • transferCofactor n a (1-z))=1 := by
    rw [Matrix.mul_smul,co]; change D⁻¹ • D • (1:Matrix _ _ ℂ)=1
    rw [smul_smul,inv_mul_cancel₀ hD,one_smul]
  have hu : IsUnit W := isUnit_iff_exists_inv.mpr ⟨_,right⟩
  refine ⟨hu,?_⟩; intro i j
  have e := (normal_pencil_reflected_green ν ε v hm k z hu).2 i j
  let x := slabTransfer hν hε hs n M k z (min i.val j.val+1)*slabTransfer hν hε hs n M k z (n-max i.val j.val+1)
  change W⁻¹ i j=x/D at e
  rw [e]; unfold slabNumerator; dsimp only; rw [scaled_cofactor_identity]
  change x/D=ρ*(1-ρ^2)*(ρ^n*x)/A^2*(1-Q)⁻¹
  change A≠0 at hA
  change 1-Q≠0 at hQ
  field_simp [hD,hA,hQ]
  linear_combination -x * eq

end
end SlabHeat3D
