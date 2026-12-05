import SlabHeat3D.WaveFrameLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
local notation "M" => Matrix Bool Bool ℂ
local notation "S" => PacketPoint → M

/-- R6 (52) before the momentum row is selected. The right slot
in localBracket applies Θ and the wave reversal separately. -/
def physicalRecordSymbol (ν ℓ l q : ℝ) (x : PacketPoint) : M :=
  let D : M := bareSymbol ν x
  D*(show M from fun i j => faceMatrixEntry ν ℓ l q i j x)*D

def EntryBound (A : M) (K : ℝ) := ∀ i j,‖A i j‖≤K

theorem entry_product {A B : M} {K L : ℝ} (a : EntryBound A K) (b : EntryBound B L) :
    EntryBound (A*B) (K*L+K*L) := by
  have e i j k := mul_le_mul (a i k) (b k j) (norm_nonneg _) ((norm_nonneg _).trans (a i k))
  intro i j
  rw [mul_apply,Fintype.sum_bool]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;> apply e

theorem bracket_bound {C F : S} {K L : ℝ} (h : 1≤L)
    (c : ∀ x,EntryBound (C x) K) (f : ∀ x,EntryBound (F x) L) (s t : Bool) (x : PacketPoint) :
    ‖localBracket C F s t x‖≤(L*K+L*K)*L+(L*K+L*K)*L := by
  have one : EntryBound 1 L := by
    intro i j
    rw [one_apply]
    split <;> simp <;> linarith
  have a : EntryBound (if s then F x else 1) L := by split; exact f _; exact one
  have b : EntryBound (if t then turnSymbol (F (reverseWave x)) else 1)ᵀ L := by
    split
    · intro i j
      have e := f (reverseWave x) j i
      cases i <;> simpa [turnSymbol] using e
    · simpa using one
  exact entry_product (entry_product a (c x)) b s t

def EntryLimit (a : ℕ → M) (A : M) :=
  ∀ i j,Tendsto (fun n => a n i j) atTop (𝓝 (A i j))

theorem entry_product_limit {a b : ℕ → M} {A B : M} (u : EntryLimit a A) (v : EntryLimit b B) :
    EntryLimit (fun n => a n*b n) (A*B) := by
  intro i j
  simp only [mul_apply]
  exact tendsto_finset_sum _ fun k _ => (u i k).mul (v k j)

theorem bracket_limit {c f : ℕ → S} {C F : S} {x : PacketPoint}
    (u : EntryLimit (fun n => c n x) (C x)) (v : EntryLimit (fun n => f n x) (F x))
    (w : EntryLimit (fun n => f n (reverseWave x)) (F (reverseWave x))) (s t : Bool) :
    Tendsto (fun n => localBracket (c n) (f n) s t x) atTop (𝓝 (localBracket C F s t x)) := by
  have a : EntryLimit (fun n => if s then f n x else 1) (if s then F x else 1) := by
    split
    · exact v
    · exact fun _ _ => tendsto_const_nhds
  have b : EntryLimit (fun n => (if t then turnSymbol (f n (reverseWave x)) else 1)ᵀ)
      (if t then turnSymbol (F (reverseWave x)) else 1)ᵀ := by
    split
    · exact fun i j => (w j i).mul_const _
    · exact fun _ _ => tendsto_const_nhds
  exact entry_product_limit (entry_product_limit a u) b s t

theorem bracket_cont {C F : S} (c : Continuous C) (f : Continuous F) (s t : Bool) :
    Continuous (localBracket C F s t) := by
  have r : Continuous reverseWave := continuous_fst.prodMk continuous_snd.neg
  have a : Continuous (fun x => if s then F x else 1) := by split; exact f; exact continuous_const
  have b : Continuous (fun x => if t then turnSymbol (F (reverseWave x)) else 1) := by
    split
    · exact continuous_matrix fun i j => ((f.comp r).matrix_elem i j).mul continuous_const
    · exact continuous_const
  exact ((a.matrix_mul c).matrix_mul b.matrix_transpose).matrix_elem s t

end
end SlabHeat3D
