import SlabHeat3D.EquilibriumLaw

/-! Exact finite-dimensional reversal of the entire discrete Brownian record. -/

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- A nonnegative measurable test of one physical step, including both endpoints. -/
abbrev SplitEdgeTest (n M : ℕ) := {f : Phase n M × Phase n M → ℝ≥0∞ // Measurable f}
private abbrev Node (n M : ℕ) := {f : Phase n M → ℝ≥0∞ // Measurable f}

private def oneNode : Node n M := ⟨fun _ => 1,measurable_const⟩

private def cellOperator (ν g ε : ℝ) (h : ℝ≥0) (e : SplitEdgeTest n M) (f : Node n M) : Node n M := by
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  let S := splitCell (n:=n) (M:=M) ν g ε h
  have hm := splitCell_measurable (n:=n) (M:=M) ν g ε h
  exact ⟨fun x => ∫⁻ u, e.1 (S (x,u)) * f.1 (S (x,u)).2 ∂reservoirNormals M,
    ((e.2.comp hm).mul (f.2.comp (measurable_snd.comp hm))).lintegral_prod_right'⟩

/-- The edge test read on physical time reversal, multiplied by the
reciprocal Gibbs density ratio at the observed edge. -/
def reversedSplitTest (ν g ε : ℝ) (h : ℝ≥0) (e : SplitEdgeTest n M) : SplitEdgeTest n M := by
  let J := momentumReverse (n:=n) (M:=M)
  have hJ : Continuous J := continuous_fst.prodMk continuous_snd.neg
  have hR : Measurable (reversePair (n:=n) (M:=M)) :=
    (hJ.measurable.comp measurable_snd).prodMk (hJ.measurable.comp measurable_fst)
  exact ⟨fun xy => expWeight (-endpointEnergyDefect ν g ε ((h:ℝ)/2) xy)*e.1 (reversePair xy),
    (expWeight_continuous.comp (endpointEnergyDefect_continuous ν g ε ((h:ℝ)/2)).neg).measurable.mul (e.2.comp hR)⟩

private def gibbsPair (ν g ε : ℝ) (a b : Node n M) :=
  ∫⁻ x, a.1 (momentumReverse x) * b.1 x ∂gibbs n M ν g ε

private theorem pair_swap (ν g ε : ℝ) (a b : Node n M) : gibbsPair ν g ε a b = gibbsPair ν g ε b a := by
  let J := momentumReverse (n:=n) (M:=M)
  have hJ := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  have H := hJ.lintegral_comp (f:=fun x => b.1 (J x)*a.1 x) ((b.2.comp hJ.measurable).mul a.2)
  simp only [J,momentumReverse,neg_neg,Prod.mk.eta] at H
  simpa only [gibbsPair,momentumReverse,mul_comm] using H

private theorem weighted_edge_swap (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (h : ℝ≥0) (F : SplitEdgeTest n M) :
    let S := splitCell (n:=n) (M:=M) ν g ε h
    let P := (gibbs n M ν g ε).prod (reservoirNormals M)
    (∫⁻ z, F.1 (S z) ∂P) = ∫⁻ z, (reversedSplitTest ν g ε h F).1 (S z) ∂P := by
  let S := splitCell (n:=n) (M:=M) ν g ε h
  let D := endpointEnergyDefect (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
  let P := (gibbs n M ν g ε).prod (reservoirNormals M)
  have hJ := (momentumReverse_gibbs (n:=n) (M:=M) ν g ε).measurable
  have hR : Measurable (reversePair (n:=n) (M:=M)) := (hJ.comp measurable_snd).prodMk (hJ.comp measurable_fst)
  have hS : Measurable S := splitCell_measurable ν g ε h
  let G := reversedSplitTest ν g ε h F
  have HD := splitCell_balance_density (M:=M) hn hν hg hε h
  change P.map S = (P.map (reversePair ∘ S)).withDensity (fun xy => expWeight (D xy)) at HD
  change (∫⁻ z, F.1 (S z) ∂P) = ∫⁻ z, G.1 (S z) ∂P
  rw [← lintegral_map G.2 hS,HD,lintegral_withDensity_eq_lintegral_mul _
    (f:=fun xy => expWeight (D xy)) (expWeight_continuous.comp (endpointEnergyDefect_continuous ν g ε ((h:ℝ)/2))).measurable G.2]
  change _ = ∫⁻ xy, expWeight (D xy)*(expWeight (-D xy)*F.1 (reversePair xy)) ∂P.map (reversePair ∘ S)
  simp only [← mul_assoc,expWeight_cancel,one_mul]
  rw [lintegral_map (f:=fun xy => F.1 (reversePair xy)) (F.2.comp hR) (hR.comp hS)]
  simp only [Function.comp_apply,reversePair,momentumReverse,neg_neg,Prod.mk.eta]

private theorem cell_duality (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (h : ℝ≥0)
    (e : SplitEdgeTest n M) (a b : Node n M) :
    gibbsPair ν g ε a (cellOperator ν g ε h e b) =
      gibbsPair ν g ε b (cellOperator ν g ε h (reversedSplitTest ν g ε h e) a) := by
  let J := momentumReverse (n:=n) (M:=M)
  let μ := gibbs n M ν g ε
  let Γ := reservoirNormals M
  letI : IsProbabilityMeasure Γ := by dsimp [Γ,reservoirNormals]; infer_instance
  let S := splitCell (n:=n) (M:=M) ν g ε h
  have hJ := (momentumReverse_gibbs (n:=n) (M:=M) ν g ε).measurable
  let E := fun (e : SplitEdgeTest n M) (a b : Node n M) =>
    (⟨fun xy => a.1 (J xy.1) * (e.1 xy * b.1 xy.2),
      (a.2.comp (hJ.comp measurable_fst)).mul (e.2.mul (b.2.comp measurable_snd))⟩ : SplitEdgeTest n M)
  have hS := splitCell_measurable (n:=n) (M:=M) ν g ε h
  have hrep (e : SplitEdgeTest n M) (a b : Node n M) :
      gibbsPair ν g ε a (cellOperator ν g ε h e b) = ∫⁻ z, (E e a b).1 (S z) ∂μ.prod Γ := by
    rw [lintegral_prod (fun z => (E e a b).1 (S z)) (((E e a b).2.comp hS).aemeasurable)]
    apply lintegral_congr; intro x
    exact (lintegral_const_mul _ (((e.2.comp hS).mul (b.2.comp (measurable_snd.comp hS))).comp
      (measurable_const.prodMk measurable_id))).symm
  rw [hrep,hrep,weighted_edge_swap hn hν hg hε h (E e a b)]
  apply lintegral_congr; intro z
  dsimp only [E,reversedSplitTest,reversePair,J,momentumReverse]
  simp only [neg_neg,Prod.mk.eta]; ac_rfl

private def cellWord (ν g ε : ℝ) (h : ℝ≥0) (l : List (SplitEdgeTest n M)) (b : Node n M) : Node n M :=
  l.foldr (cellOperator ν g ε h) b

private theorem word_duality (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (h : ℝ≥0) (l : List (SplitEdgeTest n M)) (a b : Node n M) :
    gibbsPair ν g ε a (cellWord ν g ε h l b) =
      gibbsPair ν g ε b (cellWord ν g ε h (l.reverse.map (reversedSplitTest ν g ε h)) a) := by
  induction l generalizing a b with
  | nil => exact pair_swap ν g ε a b
  | cons e l ih =>
    change gibbsPair ν g ε a (cellOperator ν g ε h e (cellWord ν g ε h l b)) = _
    rw [cell_duality hn hν hg hε, pair_swap ν g ε (cellWord ν g ε h l b),ih]
    simp [cellWord,List.foldr_append]

/-- The newest edge is stored first. Each test is read at consecutive states
of the same split path on the original prepared Wiener space. -/
def splitRecordProduct (ν g ε : ℝ) (h : ℝ≥0) :
    List (SplitEdgeTest n M) → PreparedSample n M → ℝ≥0∞
  | [], _ => 1
  | e::l, z => splitRecordProduct ν g ε h l z *
      e.1 (splitMeshState ν g ε z h l.length,splitMeshState ν g ε z h (l.length+1))

private theorem record_adapted (ν g ε : ℝ) (h : ℝ≥0) (l : List (SplitEdgeTest n M)) :
    Measurable[bathFiltration n M ((l.length:ℝ≥0)*h)] (splitRecordProduct ν g ε h l) := by
  induction l with
  | nil => exact measurable_const
  | cons e l ih =>
    have hle := (bathFiltration n M).mono (mul_le_mul_of_nonneg_right
      (show (l.length:ℝ≥0) ≤ ((l.length+1:ℕ):ℝ≥0) by exact_mod_cast Nat.le_succ _) (zero_le h))
    exact (ih.mono hle le_rfl).mul (e.2.comp
      (((splitMesh_adapted ν g ε h l.length).mono hle le_rfl).prodMk (splitMesh_adapted ν g ε h (l.length+1))))

private theorem record_expectation {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) (l : List (SplitEdgeTest n M)) (a : Node n M) :
    (∫⁻ z, splitRecordProduct ν g ε h l z * a.1 (splitMeshState ν g ε z h l.length) ∂preparedLaw n M ν g ε) =
      gibbsPair ν g ε oneNode (cellWord ν g ε h l.reverse a) := by
  let P := preparedLaw n M ν g ε
  let Γ := reservoirNormals M
  letI : IsProbabilityMeasure Γ := by dsimp [Γ,reservoirNormals]; infer_instance
  induction l generalizing a with
  | nil =>
    simp only [splitRecordProduct,List.length_nil,splitMeshState,one_mul,List.reverse_nil,cellWord,List.foldr_nil,
      gibbsPair,oneNode]
    exact prepared_initial_law.lintegral_comp a.2.aemeasurable
  | cons e l ih =>
    let k := l.length
    let X := fun z : PreparedSample n M => splitMeshState ν g ε z h k
    let W := splitRecordProduct ν g ε h l
    let S := splitCell (n:=n) (M:=M) ν g ε h
    let F := fun p : Phase n M × (BathPort M → ℝ) => e.1 (S p) * a.1 (S p).2
    have hs := splitCell_measurable (n:=n) (M:=M) ν g ε h
    have hF : Measurable F := (e.2.comp hs).mul (a.2.comp (measurable_snd.comp hs))
    let B := fun p : (ℝ≥0∞ × Phase n M) × (BathPort M → ℝ) => p.1.1 * F (p.1.2,p.2)
    have hB : Measurable B := (measurable_fst.comp measurable_fst).mul (hF.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hp := (record_adapted ν g ε h l).prodMk (splitMesh_adapted ν g ε h k)
    simp only [splitRecordProduct,List.length_cons,mul_assoc]
    change (∫⁻ z, B ((W z,X z),fun i => standardizedBath i ((k:ℝ≥0)*h) h z) ∂P) = _
    rw [prepared_fresh_integral hν hg hε _ hh hp hB]
    calc
      _ = ∫⁻ z, W z * (cellOperator ν g ε h e a).1 (X z) ∂P := by
        apply lintegral_congr; intro z
        exact lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))
      _ = _ := by simpa [cellWord,List.foldr_append] using ih (cellOperator ν g ε h e a)

/-- Exact finite-record reversal on the original prepared Brownian mesh,
against arbitrary nonnegative measurable tests on every edge simultaneously. -/
theorem splitRecord_reversal (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) (l : List (SplitEdgeTest n M)) :
    (∫⁻ z, splitRecordProduct ν g ε h l z ∂preparedLaw n M ν g ε) =
      ∫⁻ z, splitRecordProduct ν g ε h (l.reverse.map (reversedSplitTest ν g ε h)) z ∂preparedLaw n M ν g ε := by
  have H (l : List (SplitEdgeTest n M)) := record_expectation hν hg hε hh l oneNode
  simp only [oneNode,mul_one] at H
  rw [H,H,word_duality hn hν hg hε h l.reverse]
  simp

def splitEdges (ν g ε : ℝ) (h : ℝ≥0) (N : ℕ) (z : PreparedSample n M) (i : Fin N) :=
  (splitMeshState ν g ε z h i,splitMeshState ν g ε z h (i+1))

def reverseEdges {N : ℕ} (p : Fin N → Phase n M × Phase n M) (i : Fin N) :=
  reversePair (p i.rev)

private theorem edges_meas (ν g ε : ℝ) (h : ℝ≥0) (N : ℕ) :
    Measurable (splitEdges (n:=n) (M:=M) ν g ε h N) := by
  have hm (k : ℕ) := (splitMesh_adapted (n:=n) (M:=M) ν g ε h k).mono ((bathFiltration n M).le _) le_rfl
  exact measurable_pi_lambda _ fun i => (hm i).prodMk (hm (i+1))

private theorem reverseEdges_meas (N : ℕ) : Measurable (reverseEdges (n:=n) (M:=M) (N:=N)) := by
  have hJ : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  have hR : Measurable (reversePair (n:=n) (M:=M)) := (hJ.comp continuous_snd).measurable.prodMk
    (hJ.comp continuous_fst).measurable
  exact measurable_pi_lambda _ fun i => hR.comp (measurable_pi_apply i.rev)

private theorem chronological_product (ν g ε : ℝ) (h : ℝ≥0) {N : ℕ} (f : Fin N → SplitEdgeTest n M)
    (z : PreparedSample n M) :
    splitRecordProduct ν g ε h (List.ofFn f).reverse z = ∏ i, (f i).1 (splitEdges ν g ε h N z i) := by
  induction N with
  | zero => simp [splitRecordProduct]
  | succ N ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,splitRecordProduct,
      List.length_reverse,List.length_ofFn,ih,Fin.prod_univ_castSucc]
    rfl

private theorem newest_product (ν g ε : ℝ) (h : ℝ≥0) {N : ℕ} (f : Fin N → SplitEdgeTest n M)
    (z : PreparedSample n M) :
    splitRecordProduct ν g ε h (List.ofFn f) z = ∏ i, (f i.rev).1 (splitEdges ν g ε h N z i) := by
  induction N with
  | zero => simp [splitRecordProduct]
  | succ N ih =>
    rw [List.ofFn_succ]
    simp only [splitRecordProduct,List.length_ofFn,ih,Fin.prod_univ_castSucc,Fin.rev_castSucc,Fin.rev_last]
    rfl

private theorem expWeight_sum {I : Type*} (s : Finset I) (F : I → ℝ) :
    expWeight (∑ i ∈ s, F i) = ∏ i ∈ s, expWeight (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expWeight]
  | insert i s h ih => simp [h,expWeight_add,ih]

private theorem indexed_reversal (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) {N : ℕ} (f : Fin N → SplitEdgeTest n M) :
    (∫⁻ z, ∏ i, (f i).1 (splitEdges ν g ε h N z i) ∂preparedLaw n M ν g ε) =
      ∫⁻ z, expWeight (-meshDefect ν g ε h N z) *
        ∏ i, (f i).1 (reverseEdges (splitEdges ν g ε h N z) i) ∂preparedLaw n M ν g ε := by
  have H := splitRecord_reversal hn hν hg hε hh (List.ofFn f).reverse
  simp_rw [chronological_product] at H
  rw [List.reverse_reverse,List.map_ofFn] at H
  apply H.trans
  apply lintegral_congr; intro z
  rw [newest_product]
  let E := splitEdges ν g ε h N z
  let D := endpointEnergyDefect (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
  change (∏ i : Fin N, expWeight (-D (E i))*(f i.rev).1 (reversePair (E i))) = _
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← expWeight_sum,Finset.sum_neg_distrib]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun k => D (splitMeshState ν g ε z h k,splitMeshState ν g ε z h (k+1))) N
  · have H := Equiv.prod_comp (Fin.revPerm (n:=N)) (fun i : Fin N => (f i).1 (reversePair (E i.rev)))
    simpa only [Fin.revPerm_apply,Fin.rev_rev] using H

/-- The joint law of *all* consecutive original-noise edges equals the
momentum-reversed, time-reversed edge array under the reciprocal total
density. No restriction to product tests or bounded states remains. -/
theorem splitRecord_measure_reversal (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) (N : ℕ) :
    let P := preparedLaw n M ν g ε
    let A := splitEdges (n:=n) (M:=M) ν g ε h N
    P.map A = (P.withDensity (fun z => expWeight (-meshDefect ν g ε h N z))).map (reverseEdges ∘ A) := by
  classical
  let P := preparedLaw n M ν g ε
  let A := splitEdges (n:=n) (M:=M) ν g ε h N
  let R := reverseEdges (n:=n) (M:=M) (N:=N)
  let W := fun z : PreparedSample n M => expWeight (-meshDefect ν g ε h N z)
  have hA := edges_meas (n:=n) (M:=M) ν g ε h N
  have hR := (reverseEdges_meas (n:=n) (M:=M) N).comp hA
  have hW : Measurable W := expWeight_continuous.measurable.comp
    ((meshDefect_adapted ν g ε h N).mono ((bathFiltration n M).le _) le_rfl).neg
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  change P.map A = (P.withDensity W).map (R ∘ A)
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) generateFrom_pi.symm
    isPiSystem_pi (by apply Set.eq_univ_of_forall; intro x; exact mem_iUnion.mpr ⟨0,mem_univ x⟩) _ (fun _ => measure_ne_top _ _)
  · rintro s ⟨S,hS,rfl⟩
    have hm (i : Fin N) : MeasurableSet (S i) := hS i (mem_univ _)
    let f := fun i : Fin N => (⟨(S i).indicator 1,measurable_const.indicator (hm i)⟩ : SplitEdgeTest n M)
    let O := univ.pi S
    have hO : MeasurableSet O := MeasurableSet.univ_pi hm
    have hf (p : Fin N → Phase n M × Phase n M) :
        (∏ i, (f i).1 (p i)) = O.indicator (1 : (Fin N → Phase n M × Phase n M) → ℝ≥0∞) p := by
      by_cases hp : p∈O
      · rw [indicator_of_mem hp]; apply Finset.prod_eq_one
        intro i _; simp [f,indicator_of_mem (hp i (mem_univ i))]
      · rw [indicator_of_notMem hp]
        obtain ⟨i,hi⟩ : ∃ i, p i ∉ S i := by simpa [O,Set.mem_pi] using hp
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,indicator_of_notMem hi])
    have H := indexed_reversal hn hν hg hε hh f
    simp_rw [hf] at H
    change (P.map A) O = ((P.withDensity W).map (R ∘ A)) O
    rw [← lintegral_indicator_one hO,← lintegral_indicator_one (μ:=(P.withDensity W).map (R ∘ A)) hO,
      lintegral_map (f:=O.indicator 1) (g:=A) (measurable_const.indicator hO) hA,
      lintegral_map (f:=O.indicator 1) (g:=R ∘ A) (measurable_const.indicator hO) hR,
      lintegral_withDensity_eq_lintegral_mul _ hW (g:=fun z => O.indicator 1 ((R ∘ A) z)) ((measurable_const.indicator hO).comp hR)]
    exact H
  · intro _
    exact ⟨fun _ : Fin N => (univ : Set (Phase n M × Phase n M)), fun _ _ => (MeasurableSet.univ : MeasurableSet (univ : Set (Phase n M × Phase n M))), by simp⟩


end
end SlabHeat3D
