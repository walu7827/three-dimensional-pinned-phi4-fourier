import SlabHeat3D.Limit222Energy
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

/-- First realize the limsup of the absolute target. -/
theorem peak222 {z : ℕ → ℝ} (zp : ∀ n,0≤z n) {b : ℝ}
    (h : ∀ᶠ n in atTop,z n≤b) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 (limsup z atTop)) := by
  apply TopologicalSpace.FirstCountableTopology.tendsto_subseq
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨l,u,⟨a,c⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have q := isBoundedUnder_of_eventually_ge (f:=atTop) (Eventually.of_forall zp)
  exact ((frequently_lt_of_lt_limsup q.isCoboundedUnder_le a).and_eventually
    (eventually_lt_of_limsup_lt c (isBoundedUnder_of_eventually_le h))).mono (fun _ e => sub e)

/-- One subsequence for the two energies in every layer. Each coordinate
may enter its compact interval at a different board size. -/
theorem common222 {x y : ℕ → ℕ → ℝ}
    (b : ∀ i,∃ d : ℝ,0≤d ∧ ∀ᶠ n in atTop,|x n i|≤d ∧ |y n i|≤d) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ N L : ℕ → ℝ,∀ i,
      Tendsto (fun n => x (φ n) i) atTop (𝓝 (N i)) ∧
      Tendsto (fun n => y (φ n) i) atTop (𝓝 (L i)) := by
  classical
  choose d dp h using b
  let box := fun i => (Icc (-d i) (d i)) ×ˢ (Icc (-d i) (d i))
  let u := fun n i => (x n i,y n i)
  let v := fun n i => if u n i ∈ box i then u n i else (0,0)
  have mem (n i : ℕ) : v n i ∈ box i := by
    unfold v
    split
    · assumption
    · have z : (0:ℝ) ∈ Icc (-d i) (d i) := ⟨neg_nonpos.mpr (dp i),dp i⟩
      exact ⟨z,z⟩
  have cp : IsCompact (Set.univ.pi box) :=
    isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  obtain ⟨a,_,φ,m,t⟩ := cp.tendsto_subseq (x:=v) (fun n i _ => mem n i)
  refine ⟨φ,m,fun i => (a i).1,fun i => (a i).2,fun i => ?_⟩
  have q : Tendsto (fun n => u (φ n) i) atTop (𝓝 (a i)) := by
    refine (tendsto_pi_nhds.mp t i).congr' ?_
    filter_upwards [m.tendsto_atTop.eventually (h i)] with n e
    exact if_pos (show u (φ n) i ∈ box i from ⟨abs_le.mp e.1,abs_le.mp e.2⟩)
  exact ⟨(continuous_fst.tendsto _).comp q,(continuous_snd.tendsto _).comp q⟩

end
end SlabHeat3D.EulerSum
