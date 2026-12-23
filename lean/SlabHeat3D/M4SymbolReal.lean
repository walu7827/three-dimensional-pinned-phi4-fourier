import SlabHeat3D.M4SymbolFourier
import SlabHeat3D.M4GrShiftPer
import SlabHeat3D.M4DirMid

/-!
# M4: periodically sampled wave-number factors of a symbol

directional.tex, "Realization of a directional weight": "We write `[a]_i` for the symmetric product
of the position factors and the periodically sampled wave-number factors on leg `i`." The
wave-number factor of a symbol slice `a_s(k)=Ω²E(k)+sΩO(k)`, sampled on the periodic grid, is the
polarization-diagonal multiplier `polMat` with eigenvalue `a_s(k)` on `e_{k,s}`. It is real because
`a_{-s}(-k)=a_s(k)` (`E` even, `O` odd).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The complex polarization-diagonal multiplier with eigenvalues `σ`. -/
def polMatC (σ : SlabGrid n M × Bool → ℂ) : Matrix J J ℂ := fun x y => ∑ β,σ β*pe β x*conj (pe β y)

/-- Its real part. -/
def polMat (σ : SlabGrid n M × Bool → ℂ) : Matrix J J ℝ := fun x y => (polMatC σ x y).re

theorem polMat_real {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) (x y : J) :
    ((polMat σ x y:ℝ):ℂ)=polMatC σ x y := by
  have : conj (polMatC σ x y)=polMatC σ x y := by
    unfold polMatC
    rw [map_sum,← (flipB (n:=n) (M:=M)).sum_comp]
    refine sum_congr rfl fun β _ => ?_
    have h2 : pe (flipB (flipB β)) y=pe β y := by simp [flipB]
    rw [hσ,← pe_conj,← pe_conj,Complex.conj_conj]
    simp only [map_mul,Complex.conj_conj]
  exact Complex.conj_eq_iff_re.mp this

/-- `e_{k,s}` are left eigenvectors with eigenvalues `σ`. -/
theorem polMat_left {σ : SlabGrid n M × Bool → ℂ} (hσ : ∀ β,σ (flipB β)=conj (σ β)) :
    LeftEig pe (polMat σ) σ := by
  intro β s
  simp only [polMat_real hσ,polMatC,mul_sum]
  rw [sum_comm]
  have : ∀ β',∑ x,conj (pe β x)*(σ β'*pe β' x*conj (pe β' s))=σ β'*conj (pe β' s)*∑ x,conj (pe β x)*pe β' x := by
    intro β'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  simp only [this,pe_orth β,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

theorem gwv_neg (k : SlabGrid n M) : gwv (-k)=-gwv k := by
  rw [wv_neg]; rfl

/-- The sampled slice: `σ(k,s)=A_s(k)` at the grid wave vector. -/
def sampleSym (A : Bool → SlabWave → ℝ) (β : SlabGrid n M × Bool) : ℂ := (A β.2 (gwv β.1):ℂ)

theorem sampleSym_flip {A : Bool → SlabWave → ℝ} (hA : ∀ s k,A (!s) (-k)=A s k) (β : SlabGrid n M × Bool) :
    sampleSym A (flipB β)=conj (sampleSym A β) := by
  simp only [sampleSym,flipB,Equiv.coe_fn_mk,gwv_neg,hA,Complex.conj_ofReal]

/-- The slice `a_s(k)=Ω²E(k)+sΩO(k)` of a symbol. -/
def symSlice (ν : ℝ) (E O : SlabWave → ℝ) (s : Bool) (k : SlabWave) : ℝ :=
  Om ν k^2*E k+waveSign s*Om ν k*O k

theorem symSlice_flip {ν : ℝ} {E O : SlabWave → ℝ} (hE : ∀ k,E (-k)=E k) (hO : ∀ k,O (-k)=-O k)
    (s : Bool) (k : SlabWave) : symSlice ν E O (!s) (-k)=symSlice ν E O s k := by
  simp only [symSlice,Om_neg,hE,hO]
  cases s <;> simp [waveSign] <;> ring

/-- **The sampled wave-number factor** of a symbol slice: real, with eigenvalue `a_s(k)` on
`e_{k,s}`. -/
theorem symMat_left {ν : ℝ} {E O : SlabWave → ℝ} (hE : ∀ k,E (-k)=E k) (hO : ∀ k,O (-k)=-O k) :
    LeftEig pe (polMat (n:=n) (M:=M) (sampleSym (symSlice ν E O))) (sampleSym (symSlice ν E O)) :=
  polMat_left (sampleSym_flip (symSlice_flip hE hO))

end
end SlabHeat3D
