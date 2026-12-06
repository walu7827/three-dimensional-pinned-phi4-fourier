import SlabHeat3D.TimedPairMaximum
import SlabHeat3D.ReadPropagation
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


theorem timed_read_perm (B : Mat) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J k) (p : Equiv.Perm (Fin k)) :
    timedRead B h e c (K ∘ slotPerm p)=timedRead B h (e.trans p.symm) c K := by
  rfl

theorem pair_time_perm_le (B : Mat) (h : ℝ) (K : ComplexSlots J k) (p : Equiv.Perm (Fin k)) :
    pairAtTime B h (K ∘ slotPerm p)≤pairAtTime B h K := by
  apply pair_at_time_le _ _ _ (pair_at_time_nonneg _ _ _)
  intro s a b
  rw [timed_read_perm]
  exact timed_read_le _ _ _ _ _

theorem pair_time_perm (B : Mat) (h : ℝ) (K : ComplexSlots J k) (p : Equiv.Perm (Fin k)) :
    pairAtTime B h (K ∘ slotPerm p)=pairAtTime B h K := by
  refine le_antisymm (pair_time_perm_le B h K p) ?_
  have a : (K ∘ slotPerm p) ∘ slotPerm p.symm=K := by
    funext t
    exact congrArg K (funext fun i => congrArg t (p.symm_apply_apply i))
  have w := pair_time_perm_le B h (K ∘ slotPerm p) p.symm
  rwa [a] at w

theorem propagate_perm (B : Mat) (t : ℝ) (K : ComplexSlots J k) (p : Equiv.Perm (Fin k)) :
    propagateSlots B t (K ∘ slotPerm p)=propagateSlots B t K ∘ slotPerm p := by
  funext a
  change _=∑ b,(tensorEntry (coefficientEntry B t) (slotPerm p a) b:ℂ)*K b
  rw [←(slotPerm p).sum_comp (fun b => (tensorEntry (coefficientEntry B t) (slotPerm p a) b:ℂ)*K b)]
  apply sum_congr rfl; intro b _
  have e : tensorEntry (coefficientEntry B t) (slotPerm p a) (slotPerm p b)=
      tensorEntry (coefficientEntry B t) a b :=
    Equiv.prod_comp p (fun j => coefficientEntry B t (a j) (b j))
  rw [e]; rfl

theorem pair_time_propagate {t : ℝ} (ht : 0≤t) (h : ℝ) (K : ComplexSlots J k) :
    pairAtTime U h (propagateSlots U t K)≤pairAtTime U (t+h) K := by
  apply pair_at_time_le _ _ _ (pair_at_time_nonneg _ _ _)
  intro s p q
  exact (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (timed_read_propagate_mass hν hg he hs ht h _ _ K))
    (Real.sqrt_nonneg _)).trans (ordered_read_le _ _ _ _ p q)

end
end SlabHeat3D
