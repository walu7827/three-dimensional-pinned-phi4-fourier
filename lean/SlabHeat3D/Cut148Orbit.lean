import SlabHeat3D.Parts152Physical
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

local notation "Ph" => Phase n M
local notation "Six" => Fin 6 → J
local notation "Legs" => Finset (Fin 6)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

open private relabel_product relabel_reciprocal from SlabHeat3D.CumulantLabels

theorem ratio148_perm (V : Root) (μ ρ : Measure Ph) [IsProbabilityMeasure ρ]
    (σ : Equiv.Perm (Fin 6)) (u : Six) (b : Legs) :
    ratioBlock148 V μ ρ (slotPerm σ u) b=ratioBlock148 V μ ρ u (b.map σ.toEmbedding) := by
  let f := fun i x => energyChart V x (u i)
  have e (m : Measure Ph) : (fun t => labelMoment m f (t.map σ.toEmbedding))=
      labelMoment m (f ∘ σ.toEmbedding) := by
    funext t
    simp [labelMoment,prod_map,f]
  unfold ratioBlock148 momentRatio148
  rw [relabel_product,relabel_reciprocal _ _ (by simp [labelMoment]),e μ,e ρ]
  rfl

/-- Evaluate all retained sets of a given size against their actual
internal weights. Permutations may be removed only after this sum. -/
def probe148 (V : Root) (μ : Measure Ph) (d : Six → Legs → ℝ) (k : ℕ)
    (x : Ph) (u : Six) : ℂ :=
  ((∑ b ∈ powersetCard k univ,
    appellCoefficient μ (fun i y => energyChart V y (u i)) b x*d u (Finset.univ \ b):ℝ):ℂ)

theorem probe148_perm {k : ℕ} (hk : k=2 ∨ k=4) (x : Ph)
    (σ : Equiv.Perm (Fin 6)) (u : Six) :
    probe148 U G (inside148 U G H) k x (slotPerm σ u)=probe148 U G (inside148 U G H) k x u := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  letI := harmonic_probability (n:=n) (M:=M) p zero_le_one a s
  have e : powersetCard k (univ : Legs)=
      (powersetCard k univ).map (mapEmbedding σ.toEmbedding).toEmbedding := by
    rw [←powersetCard_map,map_univ_equiv]
  unfold probe148
  congr 1
  conv_rhs => rw [e,sum_map]
  refine sum_congr rfl fun b h => ?_
  have c : (Finset.univ \ b).card=2 ∨ (Finset.univ \ b).card=4 := by
    rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp h).2]
    rcases hk with rfl|rfl <;> decide
  have t : ((Finset.univ \ b).map σ.toEmbedding).card=2 ∨
      ((Finset.univ \ b).map σ.toEmbedding).card=4 := by simpa only [card_map] using c
  simp only [RelEmbedding.coe_toEmbedding,mapEmbedding_apply]
  have q := (physical148_blocks p a s u).2.2 _ t
  rw [Finset.map_sdiff,map_univ_equiv] at q
  rw [appell_map,←(physical148_blocks p a s _).2.2 _ c,ratio148_perm,
    Finset.map_sdiff,map_univ_equiv,q]
  rfl

theorem sum148_sym {f : Six → ℂ} (h : ∀ σ u,f (slotPerm σ u)=f u) (X : ComplexSlots J 6) :
    (∑ u,f u*symSlots X u)=∑ u,f u*X u := by
  have e (σ : Equiv.Perm (Fin 6)) : (∑ u,f u*X (slotPerm σ u))=∑ u,f u*X u := by
    conv_rhs => rw [←(slotPerm σ).sum_comp]
    simp only [h]
  simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,
    mul_left_comm (f _) (((Nat.factorial 6:ℝ)⁻¹:ℝ):ℂ),mul_sum]
  rw [sum_comm]
  simp only [←mul_sum,e,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
  norm_num [Nat.factorial]
  ring

end
end SlabHeat3D.EulerSum
