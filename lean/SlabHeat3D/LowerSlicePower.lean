import SlabHeat3D.GradeGrowth
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth

theorem complex_slice_symmetry {X : Type*} {K : (Fin (k+1) → X) → ℂ}
    (hk : ∀ p t,K (slotPerm p t)=K t) (i : X) (p : Equiv.Perm (Fin k)) (t : Fin k → X) :
    K (slotCons i (slotPerm p t))=K (slotCons i t) :=
  Complex.ext
    (slot_slice_symmetric (a:=fun a => (K a).re) (fun q a => congrArg Complex.re (hk q a)) i p t)
    (slot_slice_symmetric (a:=fun a => (K a).im) (fun q a => congrArg Complex.im (hk q a)) i p t)

/-- Differentiate the normalized degree r+1 block. The square root
accounts for both factorials. The constant block disappears. -/
def lowerSlice {X : Type*} (z : symmetricDegrees X (L+1)) (i : X) : symmetricDegrees X L :=
  ⟨fun a => (Real.sqrt (a.1.succ.val:ℝ):ℂ)*z.val ⟨a.1.succ,slotCons i a.2⟩,by
    intro r p t
    exact congrArg (_ * ·) (complex_slice_symmetry
      (K:=fun a => z.val ⟨r.succ,a⟩) (z.property r.succ) i p t)⟩

/-- Sum over the differentiated coordinate before estimating the
degree. No factor counts the number of sites. -/
theorem lower_slice_square {X : Type*} [Fintype X] (z : symmetricDegrees X (L+1)) :
    (∑ i,∑ a,‖(lowerSlice z i).val a‖^2)=∑ a, (a.1.val:ℝ)*‖z.val a‖^2 := by
  rw [Fintype.sum_sigma (f:=fun a : DegreeIndex X (L+1) => (a.1.val:ℝ)*‖z.val a‖^2),
    Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.cast_zero,zero_mul,sum_const_zero,zero_add]
  simp_rw [Fintype.sum_sigma (f:=fun a => ‖(lowerSlice z _).val a‖^2)]
  rw [sum_comm]
  apply sum_congr rfl; intro r _
  change _=∑ a : Fin (r.val+1) → X,(r.succ.val:ℝ)*‖z.val ⟨r.succ,a⟩‖^2
  rw [slot_sum_head]
  simp only [lowerSlice,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem lower_slice_bound {X : Type*} [Fintype X] (z : symmetricDegrees X (L+1)) :
    (∑ i,∑ a,‖(lowerSlice z i).val a‖^2)≤((L+1:ℕ):ℝ)*∑ a,‖z.val a‖^2 := by
  rw [lower_slice_square,mul_sum]
  apply sum_le_sum; intro a _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ a.1.isLt) (sq_nonneg _)

end
end SlabHeat3D
