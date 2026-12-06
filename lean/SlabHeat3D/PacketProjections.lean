import SlabHeat3D.PacketMatrix
import SlabHeat3D.HartreeMirror
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

section
variable {X : Type*} [Fintype X] {A D : X → X → ℂ} {G : ℝ}

theorem pair_midpoint (ha : PairBound A G) (hd : PairBound D G) :
    PairBound (fun i j => (A i j+D i j)/2) G := by
  intro x y
  have e : cPair (fun i j => (A i j+D i j)/2) x y=(cPair A x y+cPair D x y)/2 := by
    unfold cPair
    simp only [←sum_add_distrib,sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e,norm_div,Complex.norm_ofNat]
  linarith only [norm_add_le (cPair A x y) (cPair D x y),ha x y,hd x y]

theorem pair_transpose (ha : PairBound A G) : PairBound (fun i j => A j i) G := by
  intro x y
  have e : cPair (fun i j => A j i) x y=cPair A y x := by
    unfold cPair
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e,mul_right_comm]
  exact ha y x

theorem pair_negative_permutation (p : X ≃ X) (ha : PairBound A G) :
    PairBound (fun i j => -A (p i) (p j)) G := by
  intro x y
  have l (z : X → ℂ) : cLength (z ∘ p.symm)=cLength z := by
    unfold cLength cMass
    rw [show (∑ i,‖(z ∘ p.symm) i‖^2)=∑ i,‖z i‖^2 from
      p.symm.sum_comp (fun i => ‖z i‖^2)]
  have e : cPair (fun i j => -A (p i) (p j)) x y= -cPair A (x ∘ p.symm) (y ∘ p.symm) := by
    unfold cPair
    rw [←p.sum_comp (fun i => ∑ j,(x ∘ p.symm) i*A i j*(y ∘ p.symm) j)]
    simp only [←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←p.sum_comp (fun j => -((x ∘ p.symm) (p i)*A (p i) j*(y ∘ p.symm) j))]
    simp
  rw [e,norm_neg]
  simpa only [l] using ha (x ∘ p.symm) (y ∘ p.symm)

theorem hs_midpoint (A D : X → X → ℂ) :
    (∑ i,cMass (fun j => (A i j+D i j)/2))≤
      ((∑ i,cMass (A i))+(∑ i,cMass (D i)))/2 := by
  simp only [cMass,←sum_add_distrib,sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [norm_div,Complex.norm_ofNat]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (D i j)) 2
  nlinarith only [h,sq_nonneg (‖A i j‖-‖D i j‖)]

theorem hs_negative_permutation (p : X ≃ X) (A : X → X → ℂ) :
    (∑ i,cMass (fun j => -A (p i) (p j)))=∑ i,cMass (A i) := by
  simp only [cMass,norm_neg]
  exact (sum_congr rfl fun i _ => p.sum_comp (fun j => ‖A (p i) j‖^2)).trans
    (p.sum_comp (fun i => ∑ j,‖A i j‖^2))
end

/-- Reflect the physical layer on both the position and momentum blocks. -/
def packetMirror : J ≃ J := mirrorSite.sumCongr mirrorSite

omit [NeZero M] in
theorem packet_mirror_twice (a : J) : packetMirror (packetMirror a)=a := by
  rcases a with ⟨r,p⟩|⟨r,p⟩ <;> simp [packetMirror,mirrorSite]

def packetSym (A : J → J → ℂ) (i j : J) := (A i j+A j i)/2

/-- The two matrix projections of R12 §5, in paper order. -/
def packetOdd (A : J → J → ℂ) (i j : J) :=
  (packetSym A i j + -packetSym A (packetMirror i) (packetMirror j))/2

omit [NeZero M] in
theorem packet_odd_symmetric (A : J → J → ℂ) (i j : J) : packetOdd A i j=packetOdd A j i := by
  simp only [packetOdd,packetSym]
  ring

omit [NeZero M] in
theorem packet_odd_mirror (A : J → J → ℂ) (i j : J) :
    packetOdd A (packetMirror i) (packetMirror j)= -packetOdd A i j := by
  simp only [packetOdd,packet_mirror_twice]
  ring

theorem packet_odd_bound {A : J → J → ℂ} {G : ℝ} (ha : PairBound A G) :
    PairBound (packetOdd A) G := by
  have h := pair_midpoint ha (pair_transpose ha)
  exact pair_midpoint h (pair_negative_permutation packetMirror h)

theorem packet_odd_hs (A : J → J → ℂ) :
    (∑ i,cMass (packetOdd A i))≤∑ i,cMass (A i) := by
  have h := hs_midpoint A (fun i j => A j i)
  rw [show (∑ i,cMass (fun j => A j i))=∑ i,cMass (A i) from sum_comm] at h
  have b := hs_midpoint (packetSym A) (fun i j => -packetSym A (packetMirror i) (packetMirror j))
  rw [hs_negative_permutation] at b
  change (∑ i,cMass (packetSym A i))≤_ at h
  exact b.trans (by linarith only [h])

end
end SlabHeat3D
