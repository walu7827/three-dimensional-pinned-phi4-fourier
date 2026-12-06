import SlabHeat3D.Return44Normal
import SlabHeat3D.Return44Clock
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

theorem integrated44_normal (A : Quad) (T ξ : ℝ) (L : ComplexSlots J 4) :
    returnClock U C₀ T ξ (fourthInput U A)-energyAppellTensor U H (integrated44 U A T ξ) ∈
      orthogonalTests H (energyAppellTensor U H L) := by
  have a := fourth_input_average hν he hs A T ξ
  have b := output44_average hν he hs A T ξ
  have r : ReadsPolys 6 (slabPair H (energyAppellTensor U H L)) :=
    slabPair_reads hν he hs H (Or.inr rfl) (energy_tensor_growth _ _ _)
  rw [pair44_normal hν he hs L a.1 b.1,←(a.2 _ r).2,←(b.2 _ r).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have m := hartree_perturbation_degree C₀
    (harmonic_transition_lower hν zero_le_one he hs ht.1.le (fourth_input_poly hν he hs A)).2
  have p : output44 U A t ∈ phasePolys n M 6 := by
    rw [output44_energy hν he hs]
    exact phase_polys_mono (show 4≤6 by decide) (wick_tensor_mem _ _ _)
  exact congrArg (fun z => portPhase ξ t*z)
    ((pair44_normal hν he hs L m p).mp (output44_normal hν he hs A ht.1.le L))

/-- Substitute the clock from (123) into (119). The residual has
fourth grade by the original return split. Its normal equations
then give pointwise equality, so the true source may test it. -/
theorem from_fourth_split {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) (T ξ : ℝ) :
    fromFourth U C₀ A T ξ=energyAppellTensor U H (integrated44 U A T ξ)+
      energyAppellTensor U H (returnSixSlots U A T ξ) := by
  let E := energyAppellTensor U H (k:=4)
  let B := returnHessian U (returnInputMatrix U (forceDiagonal U (fourthWick U A))) T ξ
  let D := integrated44 U A T ξ
  let Z := energyAppellTensor U H (returnSixSlots U A T ξ)
  let f := fromFourth U C₀ A T ξ-(E D+Z)
  obtain ⟨K,h,_⟩ := (return_split hν he hs sym odd T ξ).2.2.2
  rw [high_return_remove42 hν he hs sym,input_slots44 hν he hs] at h
  change fromFourth U C₀ A T ξ+(-E (inputSlots44 U B))=E K+Z at h
  let X := K+inputSlots44 U B-D
  have eqn : f=E X := by
    have e : E X=E K+E (inputSlots44 U B)-E D := by
      funext x
      simp only [X,E,energyAppellTensor,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,
        sum_sub_distrib,sum_add_distrib]
    rw [e]
    unfold f
    rw [←sub_eq_add_neg,sub_eq_iff_eq_add] at h
    rw [h]
    abel
  have o : f ∈ orthogonalTests H (E X) := by
    have a := integrated44_normal hν he hs A T ξ X
    have b : fourthWick U (integratedHessian (Ioc 0 T) (fourthOutput U A) ξ) ∈
        orthogonalTests H (E X) :=
      (harmonic_wick_grade hν zero_le_one he hs (k:=3) X).2
        (phase_polys_mono (show 2≤3 by decide) (wick_tensor_mem _ _ _))
    have c : Z ∈ orthogonalTests H (E X) :=
      return_ortho_swap ((harmonic_wick_grade hν zero_le_one he hs (k:=5)
        (returnSixSlots U A T ξ)).2
          (phase_polys_mono (show 4≤5 by decide) (wick_tensor_mem _ _ X)))
    unfold f fromFourth
    rw [←sub_sub,sub_right_comm _ (fourthWick _ _)]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ a b) c
  rw [←eqn] at o
  apply sub_eq_zero.mp
  exact return_reference_zero hν he hs (f:=f)
    (eqn.symm ▸ phase_polys_continuous (wick_tensor_mem U H X)) o

def read44 (W : Root) (ν ε T ξ : ℝ) (A : Quad) :=
  ∫ t in Ioc 0 T,portPhase ξ t*sourceRead ν 1 ε T ξ (output44 W A t)

/-- The scalar in (119), with the original source and terminal time
in all three terms. The limit in (124) is still needed for read44. -/
theorem projected_source_split {A : Quad} (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    projectedSourceRead U C₀ ν ε T ξ A=
      read42 U ν ε T ξ (forceDiagonal U (fourthWick U A))+read44 U ν ε T ξ A+
        sourceRead ν 1 ε T ξ (energyAppellTensor U H (returnSixSlots U A T ξ)) := by
  have r : ReadsPolys 6 (sourceRead ν 1 ε T ξ (n:=n) (M:=M)) :=
    oscillatory_reads hν he hn ht ξ
  have a := sub_eq_iff_eq_add.mp (projected_remove42 hν he hs sym hn ht ξ)
  have b := output44_average hν he hs A T ξ
  rw [a,from_fourth_split hν he hs sym odd,r.add b.1 (wick_tensor_mem _ _ _),
    read44,(b.2 _ r).2,add_assoc]

end
end SlabHeat3D.EulerSum
