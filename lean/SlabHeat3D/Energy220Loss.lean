import SlabHeat3D.Same220Second
import SlabHeat3D.Loss208Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "G" => Matrix J J ℝ
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

/-- The periodic scalar multiplier λ of (208) on both polarizations. -/
def lossSymbol220 (ν : ℝ) : Sym := fun t => (loss208 ν t : ℂ) • (1 : Matrix Bool Bool ℂ)

def lossBoard220 (ν : ℝ) : G := sampled205 (lossSymbol220 ν)

theorem sample_add220 (f g : Sym) :
    (sampled205 (f+g) : G)=sampled205 f+sampled205 g := by
  ext i j
  simp only [sampled205,of_apply,bareGridLine,Pi.add_apply,Matrix.add_apply,mul_add,
    sum_add_distrib,add_div,Complex.add_re]

theorem sample_adj220 (f : Sym) :
    (sampled205 f : G)ᵀ=sampled205 (fun t i j => conj (f t j i)) := by
  ext i j
  rw [transpose_apply,sampled205,of_apply,sampled205,of_apply]
  nth_rw 1 [←Complex.conj_re]
  simp only [bareGridLine,map_div₀,map_sum,map_mul,Complex.conj_ofReal,slab_char_conj]
  rw [show -(-packetSite i+packetSite j)= -packetSite j+packetSite i by abel]

theorem sample_skew220 (f : Sym) (h : ∀ t i j,conj (f t j i)= -f t i j) :
    (sampled205 f : G)ᵀ= -sampled205 f := by
  rw [sample_adj220]
  ext i j
  simp only [sampled205,of_apply,bareGridLine,h,mul_neg,sum_neg_distrib,neg_div,
    Complex.neg_re,Matrix.neg_apply]

theorem loss_sym220 (ν : ℝ) : (lossBoard220 (n:=n) (M:=M) ν)ᵀ=lossBoard220 ν := by
  rw [lossBoard220,sample_adj220]
  congr 1
  funext t
  ext i j
  cases i <;> cases j <;> simp [lossSymbol220]

include p in
/-- The Hermitian part of D is exactly minus the loss. -/
theorem diagonal_skew220 : (D206 ν+(lossBoard220 ν : G))ᵀ= -(D206 ν+lossBoard220 ν) := by
  rw [D206,lossBoard220,←sample_add220]
  apply sample_skew220
  intro t i j
  cases i <;> cases j <;>
    simp [diagonal_form211 p,form211,spin206,lossSymbol220,loss208,real211]

end
end SlabHeat3D.EulerSum
