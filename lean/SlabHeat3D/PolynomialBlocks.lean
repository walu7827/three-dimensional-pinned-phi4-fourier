import SlabHeat3D.FrozenBlocks
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

private theorem mode_rows (t : SlabMode) (p : ℤ) (c : ℂ)
    (e : ∀ X,t.coeff X=c*fourier p (unitAngle X)) (i j : Bool) :
    HasRows (m:=m) (fun _ x y => modeMatrix t (energyIndex i x) (energyIndex j y))
      (fun z => modeSymbol t z i j) := by
  have a (n) (x y : Site n (m n)) :
      modeMatrix t (energyIndex i x) (energyIndex j y)=
        if i=t.output then
          (if j=t.input ∧ y=x+modeStep t n (m n) then t.coeff (rowPosition x.1) else 0)
        else 0 := by
    simp only [modeMatrix,index_eq_iff,(energy_index_read _ _).1,(energy_index_read _ _).2]
  simp_rw [a]
  by_cases h : i=t.output
  · by_cases k : j=t.input
    · let u : RowTerm := ⟨(t.normal,t.first,t.second),p,fun _ => c,c,tendsto_const_nhds⟩
      simp only [if_pos h,k,true_and,modeSymbol,if_true,modeValue,e]
      exact rows_single (m:=m) u
    · simp only [if_pos h,k,if_false,false_and,modeSymbol]
      exact rows_zero
  · simp only [if_neg h,modeSymbol]
    exact rows_zero

theorem polynomial_blocks {ι : Type} [Fintype ι] (P : ι → SlabMode)
    (h : ∀ a,∃ p : ℤ,∃ c : ℂ,∀ X,(P a).coeff X=c*fourier p (unitAngle X)) :
    HasBlocks (m:=m) (fun _ => slabQuantize P) (fun x => slabSymbol P x) := by
  intro i j
  choose p c e using h
  exact rows_sum (fun a => mode_rows (m:=m) (P a) (p a) (c a) (e a) i j)

theorem spatial_blocks (P : SpatialPolynomial) :
    HasBlocks (m:=m) (fun _ => P.matrix) (fun x => slabSymbol P.terms x) := by
  apply polynomial_blocks
  intro a
  exact ⟨0,(P.terms a).coeff 0,fun X => by simpa using P.fixed a X⟩

theorem face_blocks (ν ℓ l q : ℝ) (j : ℕ) :
    HasBlocks (m:=m) (fun _ => slabQuantize (faceFejer ν ℓ l q j))
      (fun x => slabSymbol (faceFejer ν ℓ l q j) x) := by
  apply polynomial_blocks
  intro a
  unfold faceFejer fejerPolynomial
  exact fejer_mode_position _ _ _ _

end
end SlabHeat3D
