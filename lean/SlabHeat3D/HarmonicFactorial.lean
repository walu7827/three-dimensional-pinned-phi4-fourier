import SlabHeat3D.HarmonicPairGram
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α]
local notation "Y" => fun (j : J) (x : Ph) => energyChart U x j

theorem harmonic_empty_cross (a : Fin 0 → J) (d : Fin (l+1) → J) :
    energyAppellGram U ρ a d=0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
  simp only [energyAppellGram,harmonic_empty_appell,one_mul]
  exact (appell_centered ρ (Y ∘ d) (harmonic_label_integrable hν hg he hs d)
    Finset.univ_nonempty).2

theorem harmonic_unequal_row (a : Fin k → J) (K : SlotArray J l) (hk : SlotSymmetric K)
    (ne : k≠l) : (∑ d,energyAppellGram U ρ a d*K d)=0 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact (ne rfl).elim
    | succ l => simp [harmonic_empty_cross]
  | succ k ih =>
    cases l with
    | zero =>
      have z (d : Fin 0 → J) : energyAppellGram U ρ a d=0 := by
        simpa only [energyAppellGram,mul_comm] using harmonic_empty_cross hν hg he hs d a
      simp [z]
    | succ l =>
      rw [harmonic_row_step hν hg he hs a K hk,
        ih (slotTail a) _ (slot_slice_symmetric hk (a 0)) (by omega),mul_zero]

theorem harmonic_factorial_row (a : Fin k → J) (K : SlotArray J k) (hk : SlotSymmetric K) :
    (∑ d,energyAppellGram U ρ a d*K d)=(k.factorial:ℝ)*K a := by
  induction k with
  | zero =>
    letI := harmonic_probability (n:=n) (M:=M) hν hg he hs
    rw [sum_eq_single a]
    · simp [energyAppellGram,harmonic_empty_appell]
    · exact fun b _ ne => (ne (Subsingleton.elim b a)).elim
    · exact fun h => (h (mem_univ _)).elim
  | succ k ih =>
    have e : slotCons (a 0) (slotTail a)=a := Fin.cons_self_tail a
    rw [harmonic_row_step hν hg he hs a K hk,
      ih (slotTail a) _ (slot_slice_symmetric hk (a 0)),e,Nat.factorial_succ]
    push_cast
    ring

theorem normalized_harmonic_row (a : Fin k → J) (K : SlotArray J k) (hk : SlotSymmetric K) :
    (∑ d,normalizedGram U ρ a d*K d)=K a := by
  have p : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have e : gramScale k k=(k.factorial:ℝ) := by
    rw [gramScale,←sq,Real.sq_sqrt p.le]
  simp_rw [normalizedGram,div_mul_eq_mul_div,←Finset.sum_div]
  rw [harmonic_factorial_row hν hg he hs a K hk,e,mul_div_cancel_left₀ _ p.ne']

theorem normalized_harmonic_unequal (a : Fin k → J) (K : SlotArray J l)
    (hk : SlotSymmetric K) (ne : k≠l) : (∑ d,normalizedGram U ρ a d*K d)=0 := by
  simp_rw [normalizedGram,div_mul_eq_mul_div,←Finset.sum_div]
  rw [harmonic_unequal_row hν hg he hs a K hk ne,zero_div]

end
end SlabHeat3D
