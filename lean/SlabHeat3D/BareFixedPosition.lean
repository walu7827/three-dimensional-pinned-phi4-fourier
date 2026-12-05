import SlabHeat3D.BareIntegralSymbol
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

/-- Freeze the slow coefficient at X on the periodic board of R9 (77).
The wave shifts, including their signs, are unchanged. -/
def atPosition (X : ℝ) (t : SlabMode) : SlabMode :=
  {t with coeff := fun _ => t.coeff X, continuous := continuous_const}

def fixedBoard {ι : Type} [Fintype ι] (P : ι → SlabMode) (X : ℝ) : Sq :=
  slabQuantize (atPosition X ∘ P)

theorem fixed_blocks {ι : Type} [Fintype ι] (P : ι → SlabMode) (X : ℝ) :
    HasBlocks (m:=m) (fun _ => fixedBoard P X) (fun z => slabSymbol P (X,z.2)) := by
  have h (i) : ∃ p : ℤ,∃ c : ℂ,∀ y,((atPosition X ∘ P) i).coeff y=c*fourier p (unitAngle y) :=
    ⟨0,(P i).coeff X,by simp [atPosition]⟩
  exact polynomial_blocks (m:=m) _ h

def SameShift (A : Sq) :=
  ∀ i j (x y z : I),A (energyIndex i (x+z)) (energyIndex j (y+z))=
    A (energyIndex i x) (energyIndex j y)

theorem fixed_same_shift {ι : Type} [Fintype ι] (P : ι → SlabMode) (X : ℝ) :
    SameShift (n:=n) (M:=M) (fixedBoard P X) := by
  intro i j x y z
  unfold fixedBoard slabQuantize
  apply sum_congr rfl
  intro a _
  simp only [Function.comp_apply,modeMatrix,index_eq_iff,(energy_index_read _ _).1,
    (energy_index_read _ _).2,atPosition]
  simp only [add_right_comm x z,add_left_inj]

omit [NeZero M] in
theorem same_shift_transpose {A : Sq} (a : SameShift A) : SameShift Aᵀ :=
  fun i j x y z => a j i y x z

theorem energy_index_sum (f : J → ℂ) : (∑ z,f z)=∑ i,∑ x,f (energyIndex i x) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm]
  rfl

theorem same_shift_mul {A B : Sq} (a : SameShift A) (b : SameShift B) : SameShift (A*B) := by
  intro i j x y z
  rw [Matrix.mul_apply,Matrix.mul_apply,energy_index_sum,energy_index_sum]
  apply sum_congr rfl
  intro k _
  rw [←Equiv.sum_comp (Equiv.addRight z)]
  exact sum_congr rfl fun u _ => congrArg₂ (· * ·) (a i k x u z) (b k j u y z)

def perSiteTrace (A : Sq) := (∑ i,A i i)/(slabVolume n M:ℂ)

theorem fixed_trace_diagonal {A : Sq} (h : SameShift A) (x : I) :
    perSiteTrace A=∑ i,A (energyIndex i x) (energyIndex i x) := by
  have e (i : Bool) (y : I) :
      A (energyIndex i y) (energyIndex i y)=A (energyIndex i x) (energyIndex i x) := by
    simpa using h i i x x (y-x)
  have v : (Fintype.card I:ℂ)=(slabVolume n M:ℂ) := by
    rw [Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    ring
  have p : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  rw [perSiteTrace,energy_index_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (fun y _ => e i y),sum_const,card_univ,nsmul_eq_mul,v]
  field_simp

end
end SlabHeat3D
