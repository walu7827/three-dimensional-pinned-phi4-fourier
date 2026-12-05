import SlabHeat3D.UnitOmittedBound
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

/-- The input conditions for R21 (186) on one board. No estimate
on the omitted terms, number of layers or degree is supplied. -/
structure SignedInput (ν B A H L G : ℝ) (n : ℕ) where
  M : ℕ
  [inst : NeZero M]
  aspect : (n:ℝ)≤A*M
  ε : ℝ
  he : 0≤ε
  scale : ε*Real.sqrt n≤H
  hs : 3*ε<ν^4
  w : ℝ → ℂ
  hw : MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n)))
  unit : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) (B*n)),‖w t‖≤1
  b : ℝ → ℂ
  ib : Integrable b
  mass : (∫ η,‖b η‖)≤L
  kernel : ∀ t,B≤t → (∫ η : ℝ,portPhase η t*b η)=0
  s : Set ℝ
  v : ℝ → ComplexSlots (SlabCoord (Site n M)) 2
  ms : MeasurableSet s
  nonneg : ∀ t ∈ s,0≤t
  hv : ∀ i,IntegrableOn (fun t => v t i) s
  op : ∀ η (x : SlabCoord (Site n M) → ℂ),
    cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤G^2*cMass x

variable {ν B A H L G : ℝ}

def signedTail (hν : 0<ν) {n : ℕ} (x : SignedInput ν B A H L G n) (p : ℕ) :=
  letI := x.inst
  omittedFrequency hν (by norm_num : (0:ℝ)≤1) x.he x.hs B x.w x.b
    (frequencyInput n x.M x.s x.v) p

/-- First fix how many signed layers to retain, then let the board grow.
The size threshold can depend on p but is uniform over these inputs. -/
theorem signed_tail_small (hν : 0<ν) (hb : 0<B) (ha : 0≤A) (hp : 1≤H) (gp : 0≤G)
    {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ p : ℕ in atTop,∀ᶠ n : ℕ in atTop,∀ x : SignedInput ν B A H L G n,
      Integrable (signedTail hν x p) ∧ ‖∫ η,signedTail hν x p η‖<δ := by
  obtain ⟨E,c,ep,es,hc,control⟩ := uniform_layer_control hν
    (show 0≤B+1 by linarith) ha
  let C := max (fullGradeExponent ν 1) (2*gradeExponent ν 1)
  have cp : 0<C := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    unfold gradeExponent
    linarith [le_max_left (0:ℝ) (degreeExponent ν 1)]
  filter_upwards [omitted_cost_small (sourceRate c C) H
    (L*(Real.sqrt B*(Real.sqrt 2*G)*(13+Real.sqrt B))) hd] with p tail
  filter_upwards [eventually_gt_atTop 0,growing_coupling_small ep H,
    growing_degree_small (H:=H) cp.le,growing_schedule hb,
    window_count_top.eventually (eventually_ge_atTop p),tail] with n hn small degree sched le bound
  intro x
  letI := x.inst
  have d : SourceDegreeBudget ν 1 x.ε C (windowCount n+1) :=
    ⟨le_max_left _ _,le_max_right _ _,degree x.ε x.he x.scale⟩
  obtain ⟨i,e⟩ := unit_omitted_bound hν (by norm_num : (0:ℝ)≤1) x.he hn x.hs B x.w hb
    (control n x.M x.aspect x.ε x.he (small x.ε x.scale) x.hs) (sched x.w x.hw) d
    hc.le cp.le hp x.scale le x.unit x.ib x.mass x.kernel x.ms x.nonneg x.hv gp x.op
  exact ⟨i,e.trans_lt bound⟩

/-- R21 (186) along every sequence of admissible boards. One may
start the sequence after the small-coupling threshold. The norm
is taken after the common frequency integral. Paper L equals p+1. -/
theorem signed_tail_limit (hν : 0<ν) (hb : 0<B) (ha : 0≤A) (hp : 1≤H) (gp : 0≤G)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ j,SignedInput ν B A H L G (n j)) :
    Tendsto (fun p => limsup (fun j => ‖∫ η,signedTail hν (x j) p η‖) atTop)
      atTop (𝓝 0) := by
  let f := fun p j => ‖∫ η,signedTail hν (x j) p η‖
  have small : ∀ δ : ℝ,0<δ → ∀ᶠ p : ℕ in atTop,∀ᶠ j : ℕ in atTop,f p j≤δ := by
    intro δ hd
    filter_upwards [signed_tail_small (L:=L) hν hb ha hp gp hd] with p h
    filter_upwards [hn.eventually h] with j hj
    exact (hj (x j)).2.le
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    filter_upwards [small 1 zero_lt_one] with p h
    apply ha'.trans_le
    apply le_limsup_of_le (isBoundedUnder_of_eventually_le h)
    intro b e
    obtain ⟨j,hj⟩ := e.exists
    exact (norm_nonneg _).trans hj
  · intro a ha'
    filter_upwards [small (a/2) (half_pos ha')] with p h
    have z : ∀ᶠ j in atTop,0≤f p j := Eventually.of_forall fun _ => norm_nonneg _
    exact (limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le h).trans_lt
      (half_lt_self ha')

end
end SlabHeat3D
