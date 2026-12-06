import SlabHeat3D.Return42Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
local notation "q" => fun (W : Root) (i : S) => energyTestRow W (siteTestRow i)
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

theorem diagonal42_mirror {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (i : S) :
    forceDiagonal U (fourthWick U A) (mirrorSite i)= -forceDiagonal U (fourthWick U A) i := by
  have e (l : S) : forceDiagonal U (fourthWick U A) l=
      ∑ b,A (.inr l) b*(q U l b:ℂ) := by
    unfold fourthWick
    rw [force_diagonal_read hν he hs sym]
    unfold forcePair cPair
    rw [sum_comm]
    simp [Pi.single_apply,apply_ite]
  rw [e,e,←packetMirror.sum_comp,←sum_neg_distrib]
  have a (j : J) : A (.inr (mirrorSite i)) (packetMirror j)= -A (.inr i) j := odd (.inr i) j
  simp only [a,polar_site_mirror hν he hs,neg_mul]

theorem output42_mirror {d : S → ℂ} (odd : ∀ i,d (mirrorSite i)= -d i)
    (t : ℝ) (x : Ph) : output42 U d t (slabReflection x)= -output42 U d t x := by
  have m (a b) : hessian42 U d t (packetMirror a) (packetMirror b)= -hessian42 U d t a b := by
    apply neg_injective
    rw [hessian42_entry,←mirrorSite.sum_comp,←neg_neg (hessian42 U d t a b),
      hessian42_entry]
    simp only [odd,polar_flow_mirror hν he hs,mul_neg,neg_mul,sum_neg_distrib,neg_neg]
  have e (y : Ph) (w : BathSample M) : referencePath U (y,w) 0=y := by
    simpa using (reference_record hν zero_le_one he hs (y,w) 0).2 0 ⟨le_rfl,le_rfl⟩
  simpa only [harmonicTransition,e,integral_const,probReal_univ,one_smul,output42] using
    mirror_fourth_input hν he hs m (le_refl 0) x

end
end SlabHeat3D.EulerSum
