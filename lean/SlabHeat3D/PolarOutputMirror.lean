import SlabHeat3D.PolarInputMirror
import SlabHeat3D.PolarBoardDistance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "Quad" => J → J → ℂ

private theorem block_mirror {a b c d : J → ℝ} {y z : J → ℂ}
    (u : ∀ i,a (packetMirror i)=b i) (v : ∀ i,c (packetMirror i)=d i)
    (w : ∀ i,y (packetMirror i)= -z i) (l : I) (i j : J) :
    fourthBlock a c y (mirrorSite l) (packetMirror i) (packetMirror j)=
      -fourthBlock b d z l i j := by
  have h : a ⬝ᵥ c=b ⬝ᵥ d := by
    unfold dotProduct
    rw [←packetMirror.sum_comp]
    simp only [u,v]
  have k : (∑ i,y i*(c i:ℂ))= -(∑ i,z i*(d i:ℂ)) := by
    rw [←packetMirror.sum_comp]
    simp only [v,w,neg_mul,sum_neg_distrib]
  have m : a (.inr (mirrorSite l))=b (.inr l) := u (.inr l)
  have t : y (.inr (mirrorSite l))= -z (.inr l) := w (.inr l)
  simp only [fourthBlock,h,k,m,t,u,v,w]
  ring

theorem polar_output_mirror {A : Quad}
    (h : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (t : ℝ) (a b : J) :
    fourthOutput W A t (packetMirror a) (packetMirror b)= -fourthOutput W A t a b := by
  rw [fourth_output_blocks,fourth_output_blocks,←mirrorSite.sum_comp,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mirrorSite.sum_comp,←sum_neg_distrib]
  exact sum_congr rfl fun l _ => block_mirror (polar_flow_mirror p he s t i)
    (polar_site_mirror p he s l) (polar_momentum_mirror p he s h t i) l a b

/-- The short matrix itself has both symmetries. Thus projection of
its finite approximation costs only the existing short HS error. -/
theorem polar_integrated_project {A : Quad}
    (h : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (t ξ : ℝ) :
    let H := integratedHessian (Ioc 0 t) (fourthOutput W A) ξ
    packetOdd H=H := by
  intro H
  have o (i j) : H (packetMirror i) (packetMirror j)= -H i j := by
    simp only [H,integratedHessian,polar_output_mirror p he s h,mul_neg,integral_neg]
  have u (i j : J) : H j i=H i j := by
    have e' (v : ℝ) : fourthOutput W A v j i=fourthOutput W A v i j := by
      rw [fourth_output_blocks,fourth_output_blocks]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      unfold fourthBlock
      ring
    simp only [H,integratedHessian,e']
  funext i j
  simp only [packetOdd,packetSym,o,u i j]
  ring

theorem polar_projection_cost (A H : Mat) (h : packetOdd H=H)
    (u : Fin (n+1) → ℂ) (f : Fn) :
    let D := of (packetHessian (M:=M) u f)
    hsDistance (A-D) (packetOdd (A-D))≤2*hsDistance H A := by
  intro D
  have e : packetOdd (H-D)=H-D := by
    funext i j
    have q := congrFun (congrFun h i) j
    have b (i j) : D (packetMirror i) (packetMirror j)= -D i j := packet_odd_mirror _ i j
    have a : D j i=D i j := packet_odd_symmetric _ j i
    simp only [packetOdd,packetSym,sub_apply,b,a] at q ⊢
    linear_combination q
  have k : hsDistance (H-D) (A-D)=hsDistance H A := by
    simp only [hsDistance,sub_apply,sub_sub_sub_cancel_right]
  refine (hs_distance_triangle _ (H-D) _).trans ?_
  rw [short_distance_symm (A-D),k,two_mul]
  apply add_le_add le_rfl
  rw [←k]
  exact (show hsDistance (H-D) (packetOdd (A-D))=
    hsDistance (packetOdd (H-D)) (packetOdd (A-D)) by rw [e]).trans_le
      (polar_distance_project _ _)

end
end SlabHeat3D
