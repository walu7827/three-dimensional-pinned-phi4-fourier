import SlabHeat3D.Pair194Bijection
import SlabHeat3D.Pair194Cov
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J k
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "γ" => gibbs n M ν 1 ε
local notation "L" => Fin k ⊕ Fin k
local notation "A₀" => leftLabels (Fin k) (Fin k)
local notation "Part" => Finpartition (Finset.univ : Finset L)

open Classical
def pairGram194 (B : Mat) (μ : Measure (Phase n M)) (x y : Fin k → J) :=
  ∑ q ∈ crossingPartitions A₀ univ with (∀ b ∈ q.parts,b.card=2),
    ∏ b ∈ q.parts,jointCumulant μ (fun i z => energyChart B z (Sum.elim x y i)) b

/-- Exact remainder before subtracting the four-point first variation. -/
def otherGram194 (B : Mat) (μ : Measure (Phase n M)) (x y : Fin k → J) :=
  ∑ q ∈ crossingPartitions A₀ univ with twoInputs194 q,
    ∏ b ∈ q.parts,jointCumulant μ (fun i z => energyChart B z (Sum.elim x y i)) b

theorem energy_split194 (x y : Fin k → J) :
    energyAppellGram U γ x y=pairGram194 U γ x y+otherGram194 U γ x y := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  let v := hartreeProfile n M p zero_le_one a s
  let F := fun i z => energyChart U z (Sum.elim x y i)
  have hv : ∀ i,0≤v i := fun i =>
    ((physical_hartree_self_consistent p zero_le_one a s).1 i).1.le
  have b := (static_appell_gram p zero_le_one a
    (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) v hv F
    (fun i => (energy_chart_linear_poly U (Sum.elim x y i)).temperate) A₀ univ).2
  rw [static_law_actual,Finset.univ_inter,show Finset.univ\A₀=Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩ by
    ext i; cases i <;> simp [leftLabels]] at b
  unfold leftLabels at b
  simp_rw [appell_map] at b
  let f := fun q : Part => ∏ t ∈ q.parts,jointCumulant γ F t
  have e : energyAppellGram U γ x y=∑ q ∈ crossingPartitions A₀ univ,f q := b
  rw [e,←sum_filter_add_sum_filter_not _ twoInputs194 f,add_comm]
  congr 1
  unfold pairGram194
  rw [sum_filter,sum_filter]
  apply sum_congr rfl; intro q hq
  simp only [blocks194 hq le_rfl,true_and]
  rfl

include p a in
theorem bonds194 (B : Mat) (x y : Fin k → J) :
    pairGram194 B γ x y=∑ σ : Equiv.Perm (Fin k),tensorEntry (cov194 B γ) x (slotPerm σ y) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  let F := fun i : L => energyLeg B (Sum.elim x y i)
  unfold pairGram194
  rw [permutations194]
  refine sum_congr rfl fun σ _ => prod_congr rfl fun i _ => ?_
  have e : jointCumulant γ (fun j z => F j z) (bond194 i (σ i))=
      labelMoment γ (fun j z => F j z) (bond194 i (σ i)) :=
    pair_log_of_singleton_zero _ (by simp [labelMoment])
      (fun t ht => gibbs_linear_odd F t (by rw [ht]; decide)) (by simp [bond194])
  refine e.trans ?_
  simp only [labelMoment,bond194,prod_pair Sum.inl_ne_inr]
  rfl

def pairAction194 (B : Mat) (μ : Measure (Phase n M)) (K : X) (x : Fin k → J) :=
  (k.factorial:ℂ)⁻¹ * ∑ y,(pairGram194 B μ x y:ℂ)*K y

include p a in
/-- The j! bijections cancel the Gram normalization on symmetric inputs. -/
theorem normalized194 (B : Mat) {K : X} (hk : ∀ σ y,K (slotPerm σ y)=K y) (x : Fin k → J) :
    pairAction194 B γ K x=∑ y,(tensorEntry (cov194 B γ) x y:ℂ)*K y := by
  let f := fun y => (tensorEntry (cov194 B γ) x y:ℂ)*K y
  have e (σ : Equiv.Perm (Fin k)) :
      (∑ y,(tensorEntry (cov194 B γ) x (slotPerm σ y):ℂ)*K y)=∑ y,f y := by
    simpa only [f,hk] using Equiv.sum_comp (slotPerm σ) f
  simp only [pairAction194,bonds194 p a,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  simp_rw [e]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by exact_mod_cast k.factorial_ne_zero)]

end
end SlabHeat3D.EulerSum
