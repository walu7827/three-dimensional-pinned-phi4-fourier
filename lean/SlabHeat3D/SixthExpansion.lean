import SlabHeat3D.SixthConstant
import SlabHeat3D.SixthCollect
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Quad" => J → J → ℂ
local notation "Ph" => Phase n M

local notation "Six" => Fin 6 → J
local notation "Y" => fun (u : Six) i x => energyChart U x (u i)

/-- Coefficient comparison with all six occurrences still labelled. -/
theorem label148_change (u : Six) (x : Ph) :
    let d := inside148 U G H u
    let f := fun b => appellCoefficient G (Y u) b x
    energyAppell U H u x=energyAppell U G u x+
      (∑ b ∈ powersetCard 4 univ,f b*d (univ \ b))+
      (∑ b ∈ powersetCard 2 univ,f b*d (univ \ b))+ratioBlock148 U G H u univ := by
  intro d f
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  obtain ⟨one,odd,e⟩ := physical148_blocks p a s u
  have t (k : ℕ) (v : k=2 ∨ k=4) :
      (∑ b ∈ powersetCard k univ,f b*ratioBlock148 U G H u (univ \ b))=
        ∑ b ∈ powersetCard k univ,f b*d (univ \ b) := by
    refine sum_congr rfl fun b h => congrArg (f b*·) (e _ ?_)
    obtain ⟨sub,c⟩ := mem_powersetCard.mp h
    rw [card_sdiff_of_subset sub,Finset.card_univ,Fintype.card_fin,c]
    omega
  have z : f ∅=1 := by
    have h := congrFun (appell_normalization G (Y u) x) ∅
    rw [subset_product_empty] at h
    simpa [labelMoment,labelProduct] using h
  have q := six148_split f _ one odd
  rw [t 4 (Or.inr rfl),t 2 (Or.inl rfl),z,one_mul] at q
  exact (congrFun (ratio148_change G H (Y u) x) univ).trans q

/-- R17 (148). The two lower tensors keep the order of external
labels and sum all choices of the internal labels. -/
theorem tensor148_change (K : ComplexSlots J 6) (odd : ∀ b,K (flip148 b)= -K b) :
    energyAppellTensor U H K=energyAppellTensor U G K+
      energyAppellTensor U G (collect148 K (inside148 U G H) 4)+
      energyAppellTensor U G (collect148 K (inside148 U G H) 2) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  funext x
  simp only [Pi.add_apply,collect148_test]
  unfold energyAppellTensor
  simp only [label148_change p a s,Complex.ofReal_add,add_mul,sum_add_distrib,
    constant148_zero p a s K odd,add_zero]

theorem r17_148 {A : Quad} (h : ReturnInput A) {L : ℝ} (l : 0≤L) (T ξ : ℝ) :
    let K := cut148 U A L T ξ
    energyAppellTensor U H K=energyAppellTensor U G K+
      energyAppellTensor U G (collect148 K (inside148 U G H) 4)+
      energyAppellTensor U G (collect148 K (inside148 U G H) 2) :=
  tensor148_change p a s _ (cut148_mirror p a s h l T ξ)

end
end SlabHeat3D.EulerSum
