import SlabHeat3D.InsertionChain
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

private theorem move_ports {α β : Type*} [Fintype α] [Fintype β] (f : α → β → β → ℝ) :
    (∑ i, ∑ b, ∑ d, f i b d)=∑ b, ∑ d, ∑ i, f i b d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem pair_reindex {α β : Type*} [Fintype α] [Fintype β]
    (f : α × α × α × α × β × β → ℝ) :
    (∑ w, f w)=∑ b, ∑ d, ∑ i, ∑ j, ∑ k, ∑ l, f (i,k,j,l,b,d) := by
  simp only [Fintype.sum_prod_type]
  simp_rw [move_ports (α:=α) (β:=β)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ
local notation "Ω" => PreparedSample n M
local notation "P" => LagPoint n M

def sampleKernel (c : Field n M) (x : P → ℝ) (a b d e : P) :=
  centeredFour (fun p : P => c p.2) a b d e x

theorem sample_pair_integral (V : VType) (c : Field n M) (x : P → ℝ)
    (s : ℝ) (i k j l : I) (b d : BathPort M) :
    (∫ p in trackDomain s, pairedTerm V (sampleKernel c x) (i,k,j,l,b,d) (s,p))=
      bathParity b*bathParity d*
        ((∫ r in insertionDomain s, chainSample V c x s i j b d r)*
         (∫ r in insertionDomain s, chainSample V c x s k l b d r)) := by
  rw [←insertion_product,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [pairedTerm,sampleKernel,centeredFour,chainWeight,chainSample]
  ring

def insertionSquare (V : VType) (a : ℝ → Field n M) (s : ℝ) :=
  (∑ b : BathPort M, ∑ d : BathPort M, bathParity b*bathParity d*
    (secondInsertion V a (heatSite b) s (heatSite d))^2)/(2*area M)

theorem square_graph (V : VType) (ε : ℝ) (c : Field n M) {x : P → ℝ}
    (h : ∀ i, Continuous (fun r => x (r,i))) {s : ℝ} (hs : 0≤s) :
    insertionSquare V (fieldRate ε c x) s=pairedGraph V ε (sampleKernel c x) s := by
  unfold insertionSquare pairedGraph area
  rw [pair_reindex (α:=I) (β:=BathPort M),div_mul_eq_mul_div]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [ordered_insertion V ε c h hs,sample_pair_integral]
  rw [mul_pow,show (∑ i, ∑ j, ∫ r in insertionDomain s, chainSample V c x s i j b d r)^2=
    (∑ i, ∑ j, ∫ r in insertionDomain s, chainSample V c x s i j b d r)*
    (∑ k, ∑ l, ∫ r in insertionDomain s, chainSample V c x s k l b d r) from sq _]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring


end
end SlabHeat3D
