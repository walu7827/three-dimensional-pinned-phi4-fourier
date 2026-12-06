import SlabHeat3D.Double148Labels
import SlabHeat3D.Double148Gap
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
local notation "Mat" => Matrix J J ℂ

local notation "Ph" => Phase n M
local notation "Six" => Fin 6 → J

def tuple148 (X : Type*) (σ : Equiv.Perm (Fin 6)) :
    (X × X × X × X × X × X) ≃ (Fin 6 → X) where
  toFun q := ![q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2] ∘ σ.symm
  invFun u := (u (σ 0),u (σ 1),u (σ 2),u (σ 3),u (σ 4),u (σ 5))
  left_inv q := by simp only [Function.comp_apply,Equiv.symm_apply_apply]; rfl
  right_inv u := by
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    fin_cases j <;> rfl

def contract148 (σ : Equiv.Perm (Fin 6)) (D : Mat) (X : ComplexSlots J 6) : Mat :=
  Matrix.of fun b c => ∑ u,if u (σ 0)=b ∧ u (σ 1)=c then
    D (u (σ 2)) (u (σ 3))*D (u (σ 4)) (u (σ 5))*X u else 0

theorem contract148_sum (σ : Equiv.Perm (Fin 6)) (D : Mat) (X : ComplexSlots J 6) (b c : J) :
    contract148 σ D X b c=∑ i,∑ j,∑ k,∑ l,D i j*D k l*X (tuple148 J σ (b,c,i,j,k,l)) := by
  rw [contract148,Matrix.of_apply,←(tuple148 J σ).sum_comp]
  have e (q : J × J × J × J × J × J) :
      (tuple148 J σ (q)) ∘ σ= ![q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2] := by
    funext i
    simp [tuple148]
  have w (q) (i) := congrFun (e q) i
  simp only [Function.comp_apply] at w
  simp only [Fintype.sum_prod_type,w,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [Fintype.sum_eq_single b]
  · rw [Fintype.sum_eq_single c]
    · simp only [true_and,if_true]
      rfl
    · intro j h
      simp [h]
  · intro i h
    simp [h]

theorem pairSet148 (V : Root) (μ ρ : Measure Ph) (u : Six) (b : Kept148) :
    (pair148 V μ ρ u b.val:ℂ)=diff148 V μ ρ (u (retain148 b 0)) (u (retain148 b 1)) := by
  rw [kept148_set,pair148_entry _ _ _ _ ((retain148 b).injective.ne (by decide))]
  rfl

end
end SlabHeat3D.EulerSum
