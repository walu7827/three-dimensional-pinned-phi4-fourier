import SlabHeat3D.RestartEnergy
/-! A continuous-time maximal inequality for the unscaled reservoir increments,
derived from symmetry of the fresh Gaussian increment at each deterministic time. -/
namespace SlabHeat3D
open TopologicalSpace Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem law_preimage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {μ : Measure ℝ} (hf : HasLaw f μ P) {S : Set ℝ} (hS : MeasurableSet S) :
    P (f ⁻¹' S)=μ S := by rw [←hf.map_eq,Measure.map_apply_of_aemeasurable hf.aemeasurable hS]

private theorem favorable_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {v : ℝ≥0} (hf : HasLaw f (gaussianReal 0 v) P) :
    1 ≤ 2*(P).real {z | 0≤f z} := by
  have hn : HasLaw (-f) (gaussianReal 0 v) P := by simpa using gaussianReal_neg hf
  have he := (law_preimage hn measurableSet_Ici (S:=Ici 0)).trans (law_preimage hf measurableSet_Ici).symm
  have hreal : (P).real {z | f z≤0}=(P).real {z | 0≤f z} := by simpa [Measure.real,preimage] using congrArg ENNReal.toReal he
  have hu : {z | f z≤0} ∪ {z | 0≤f z}=univ := by ext z; simp [le_total]
  have h := measureReal_union_le (μ:=P) {z | f z≤0} {z | 0≤f z}
  rw [hu,probReal_univ,hreal] at h
  linarith

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "P" => preparedLaw n M ν g ε
local notation "ℱ" => bathFiltration n M
include hν hg hε

private theorem increment_measurable_at (i : BathPort M) (a s t : ℝ≥0) (hst : s≤t) :
    Measurable[ℱ (a+t)] (bathIncrement (n:=n) i a s) := by
  have hm := (portBrownian_filtered (n:=n) hν hg hε i).stronglyAdapted
  exact ((hm (a+s)).measurable.mono ((ℱ).mono (by gcongr)) le_rfl).sub
    ((hm a).measurable.mono ((ℱ).mono (by simp)) le_rfl)

private theorem favorable_event (i : BathPort M) (a s H : ℝ≥0) (hs : s≤H) (c r : ℝ)
    {A : Set (PreparedSample n M)} (hm : MeasurableSet[ℱ (a+s)] A)
    (hA : ∀ z ∈ A, r<c*bathIncrement i a s z) :
    (P).real A ≤ 2*(P).real (A ∩ {z | r<c*bathIncrement i a H z}) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let F := fun z : PreparedSample n M => c*bathIncrement i (a+s) (H-s) z
  let S := {z | 0≤F z}
  have hf := gaussianReal_const_mul (bathIncrement_law (n:=n) hν hg hε i (a+s) (H-s)) c
  have hhalf : 1≤2*(P).real S := favorable_half (by simpa only [mul_zero] using hf)
  have hfm : MeasurableSet[MeasurableSpace.comap (futureBath (n:=n) (M:=M) (a+s)) inferInstance] S := by
    let f := fun x : BathSample M => c*x i (H-s)
    have h : Measurable f := measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply i))
    exact (h.comp (comap_measurable _)) measurableSet_Ici
  have he := (Indep_iff ..).mp (futureBath_indep_filtration hν hg hε (a+s)).symm A S hm hfm
  have eq : (P).real (A∩S)=(P).real A*(P).real S := by simpa only [Measure.real,ENNReal.toReal_mul] using congrArg ENNReal.toReal he
  have hsub : A∩S ⊆ A∩{z | r<c*bathIncrement i a H z} := by
    intro z hz
    have ht : a+s+(H-s)=a+H := by rw [add_assoc, add_tsub_cancel_of_le hs]
    have hpos := hz.2
    change 0≤c*(portBrownian i (a+s+(H-s)) z-portBrownian i (a+s) z) at hpos
    rw [ht] at hpos
    have hp := hA z hz.1
    refine ⟨hz.1,?_⟩
    dsimp only [bathIncrement,mem_setOf_eq] at hp ⊢
    linarith only [hpos,hp]
  have h1 := mul_le_mul_of_nonneg_left hhalf (measureReal_nonneg (μ:=P) (s:=A))
  have h2 := measureReal_mono (μ:=P) hsub
  nlinarith only [eq,h1,h2]

private def crosses (a : ℝ≥0) (i : BathPort M) (c r : ℝ) (S : Finset ℝ≥0) :
    Set (PreparedSample n M) := {z | ∃ s ∈ S, r<c*bathIncrement i a s z}

private theorem crosses_at (a t : ℝ≥0) (i : BathPort M) (c r : ℝ) (S : Finset ℝ≥0)
    (hS : ∀ s ∈ S, s≤t) : MeasurableSet[ℱ (a+t)] (crosses (n:=n) a i c r S) := by
  have eq : crosses (n:=n) a i c r S = ⋃ s ∈ S, {z | r<c*bathIncrement i a s z} := by ext; simp [crosses]
  rw [eq]
  apply MeasurableSet.biUnion S.countable_toSet
  intro s hs
  exact measurableSet_lt measurable_const (measurable_const.mul (increment_measurable_at hν hg hε i a s t (hS s hs)))

private theorem finite_crossing (a H : ℝ≥0) (i : BathPort M) (c r : ℝ)
    (S : Finset ℝ≥0) (hS : ∀ s∈S, s≤H) :
    (P).real (crosses a i c r S) ≤ 2*(P).real (crosses a i c r S ∩ {z | r<c*bathIncrement i a H z}) := by
  classical
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  induction S using Finset.induction_on_max with
  | empty => simp [crosses]
  | insert s S hlt ih =>
    let A := crosses (n:=n) a i c r S
    let E := {z : PreparedSample n M | r<c*bathIncrement i a H z}
    let B := {z : PreparedSample n M | r<c*bathIncrement i a s z} \ A
    have hs := hS s (Finset.mem_insert_self ..)
    have hB : MeasurableSet[ℱ (a+s)] B := (measurableSet_lt measurable_const
      (measurable_const.mul (increment_measurable_at hν hg hε i a s s le_rfl))).diff
        (crosses_at hν hg hε a s i c r S (fun k hk => (hlt k hk).le))
    have hB' := ((ℱ).le _) _ hB
    have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_const.mul (bathIncrement_measurable ..))
    have he : crosses (n:=n) a i c r (insert s S) = A ∪ B := by
      ext z
      simp only [crosses,A,B,mem_setOf_eq,mem_union,mem_diff,Finset.mem_insert]
      grind
    have hdis : Disjoint A B := disjoint_left.mpr (fun _ ha hb => hb.2 ha)
    have hdis' : Disjoint (A∩E) (B∩E) := hdis.mono inter_subset_left inter_subset_left
    change _ ≤ 2*(P).real (_∩E)
    rw [he,union_inter_distrib_right,measureReal_union hdis hB',measureReal_union hdis' (hB'.inter hE)]
    have ha := ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))
    have hb := favorable_event hν hg hε i a s H hs c r hB (fun _ hz => hz.1)
    change (P).real A ≤ 2*(P).real (A∩E) at ha
    change (P).real B ≤ 2*(P).real (B∩E) at hb
    linarith

/-- One-sided continuous-time maximum of any scalar multiple of one reservoir
increment. Symmetry of the fresh increment costs at most a factor two. -/
theorem bath_continuous_crossing (i : BathPort M) (a H : ℝ≥0) (c r : ℝ) :
    (P) {z | ∃ t : Icc (0:ℝ≥0) H, r<c*bathIncrement i a t z} ≤
      2*(P) {z | r<c*bathIncrement i a H z} := by
  classical
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let I := Icc (0:ℝ≥0) H
  letI : Nonempty I := ⟨⟨0,le_rfl,zero_le _⟩⟩
  let q := denseSeq I
  let S (k : ℕ) := (Finset.range k).image (fun j => (q j).val)
  let E := {z : PreparedSample n M | r<c*bathIncrement i a H z}
  have hmon : Monotone (fun k => crosses (n:=n) a i c r (S k)) := by
    intro j k hj z hz
    obtain ⟨s,hs,ht⟩ := hz
    exact ⟨s,Finset.image_subset_image (Finset.range_mono hj) hs,ht⟩
  have he : {z : PreparedSample n M | ∃ t : I, r<c*bathIncrement i a t z} =
      ⋃ k, crosses a i c r (S k) := by
    ext z
    constructor
    · rintro ⟨t,ht⟩
      have hc : Continuous (fun u : I => c*bathIncrement i a u z) :=
        continuous_const.mul (((continuous_brownian (z.2 i)).comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
      obtain ⟨j,hj⟩ := (denseRange_denseSeq I).exists_mem_open (isOpen_lt continuous_const hc) ⟨t,ht⟩
      exact mem_iUnion.mpr ⟨j+1,(q j).val,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self j)),hj⟩
    · intro h
      obtain ⟨k,s,hs,ht⟩ := mem_iUnion.mp h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
      exact ⟨q j,ht⟩
  rw [he,hmon.measure_iUnion]
  apply iSup_le
  intro k
  have hh := finite_crossing (n:=n) hν hg hε a H i c r (S k) (fun s hs => by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs; exact (q j).property.2)
  have h' : (P).real (crosses a i c r (S k)) ≤ 2*(P).real E :=
    hh.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by norm_num))
  simpa only [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat,ofReal_measureReal (μ:=P) (s:=E) (measure_ne_top P _),
    ofReal_measureReal (μ:=P) (s:=crosses a i c r (S k)) (measure_ne_top P _)] using ENNReal.ofReal_le_ofReal h'

/-- The norm of the finite record exceeds r only when some port, on some cell,
crosses r or -r. All comparison variables have the original endpoint law. -/
theorem meshNoise_tail (h : ℝ≥0) (N : ℕ) (r : ℝ) (hr : 0≤r) :
    (P) {z | r<‖meshNoise h N z‖} ≤
      (4*(Fintype.card (Fin N × BathPort M):ℝ≥0∞))*(gaussianReal 0 h) {x | r < abs x} := by
  classical
  let F (k : Fin N × BathPort M) (c : ℝ) := {z : PreparedSample n M |
    ∃ t : Icc (0:ℝ≥0) h, r<c*bathIncrement k.2 ((k.1.val:ℝ≥0)*h) t z}
  let E := {x : ℝ | r < abs x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_abs
  have htail (k : Fin N × BathPort M) (c : ℝ) (hc : |c|=1) : (P) (F k c) ≤ 2*(gaussianReal 0 h) E := by
    apply (bath_continuous_crossing hν hg hε k.2 ((k.1.val:ℝ≥0)*h) h c r).trans
    gcongr
    rw [← law_preimage (bathIncrement_law (n:=n) hν hg hε k.2 ((k.1.val:ℝ≥0)*h) h) hE]
    apply measure_mono
    intro z hz
    have hh := le_abs_self (c*bathIncrement k.2 ((k.1.val:ℝ≥0)*h) h z)
    rw [abs_mul,hc,one_mul] at hh
    exact lt_of_lt_of_le hz hh
  have hsub : {z : PreparedSample n M | r<‖meshNoise h N z‖} ⊆ ⋃ k, (F k 1 ∪ F k (-1)) := by
    intro z hz
    change r<‖meshNoise h N z‖ at hz
    by_contra hh
    apply (not_le_of_gt hz) ((ContinuousMap.norm_le _ hr).mpr ?_)
    intro t
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro k
    let u : Icc (0:ℝ≥0) h := ⟨t.val.toNNReal,zero_le _,Real.toNNReal_le_iff_le_coe.mpr t.2.2⟩
    have he : meshNoise h N z t k = bathIncrement k.2 ((k.1.val:ℝ≥0)*h) u z := by
      dsimp [meshNoise,bathIncrement,faceRecord,portBrownian,bathPath,u]
      congr 2 <;> apply NNReal.eq <;> simp [t.2.1,mul_nonneg]
    rw [he,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · by_contra! hn
      exact hh (mem_iUnion.mpr ⟨k,Or.inr ⟨u,by linarith⟩⟩)
    · by_contra! hn
      exact hh (mem_iUnion.mpr ⟨k,Or.inl ⟨u,by simpa using hn⟩⟩)
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc
    _ ≤ ∑ _k : Fin N × BathPort M, (2*(gaussianReal 0 h) E + 2*(gaussianReal 0 h) E) :=
      Finset.sum_le_sum (fun k _ => (measure_union_le ..).trans (add_le_add (htail k 1 (by norm_num)) (htail k (-1) (by norm_num))))
    _ = _ := by simp [E,nsmul_eq_mul]; ring

end
end SlabHeat3D
