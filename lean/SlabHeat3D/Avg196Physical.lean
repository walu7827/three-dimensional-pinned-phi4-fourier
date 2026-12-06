import SlabHeat3D.Avg196Triple
import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable {k : ℕ}
local notation "Jₙ" => fun n => SlabCoord (Site n (m n))

include a scale in
private theorem cost_limit196 (ν B R : ℝ) (k : ℕ) (L : ℝ) :
    Tendsto (fun n => cost196 ν B R k (ε n) (Real.sqrt (1/((n:ℝ)+1))) L) atTop (𝓝 0) := by
  have h : Continuous (fun z : ℝ × ℝ => cost196 ν B R k z.1 z.2 L) := by
    unfold cost196
    fun_prop
  have t := (h.tendsto (0,0)).comp ((coupling198 a scale).prodMk_nhds
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt :
      Tendsto (fun n : ℕ => Real.sqrt (1/((n:ℝ)+1))) atTop (𝓝 0)))
  simpa only [Function.comp_def,show cost196 ν B R k 0 0 L=0 by simp [cost196] ] using t

include scale hd aspect in
/-- R22 (196), the fixed-offset terms. The two position legs returned
at the common site are followed by the shifted position or momentum
leg. The tail may include bounded site weights and boundary masks.
Only its stacked square sum is controlled. Choose R before n. -/
theorem fixed_offset196 (hB : 0≤B) (η : ℝ)
    (y : ∀ n,Site n (m n) → Site n (m n)) (c : ℕ → Bool)
    (H : ∀ n,3*ε n<ν^4 → Site n (m n) → ComplexSlots (SlabCoord (Site n (m n))) k)
    {L : ℝ} (weight : ∀ᶠ n in atTop,∀ s,stack194 (fun i => layerSize (H n s i))≤L) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let U := W n s
      let X := symSlots (mixedSlots (lagRow44 U false) (lagRow44 U (c n) ∘ y n) (H n s))
      sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) U X)
      else 0) atTop (𝓝 0) := by
  obtain ⟨E,C,e,es,hc,decay⟩ := slab_position_decay p zero_le_one hd
  let D₀ := Real.sqrt (26*(mixedCost44 ν C*(1/ν^2)^2))
  let A := Real.sqrt B*(Real.sqrt (2*((k+3).factorial:ℝ))*(D₀*L))
  let G := Real.exp (fullGradeExponent ν 1*(((k+2+3:ℕ):ℝ)+1)^4)
  have small : ∀ᶠ n in atTop,ε n*G≤1/10 := by
    have t := (coupling198 a scale).mul_const G
    rw [zero_mul] at t
    exact t.eventually (ge_mem_nhds (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have lim : Tendsto (fun R : ℝ => A/Real.sqrt R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  obtain ⟨R,hr,b⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (lim.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have t := cost_limit196 a scale ν B R (k+2) (readingScale ν^3*L)
  filter_upwards [aspect,weight,small,(coupling198 a scale).eventually (ge_mem_nhds e),
    eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop R),
    t.eventually (gt_mem_nhds (half_pos hδ))] with n asp mass sm ee hn rn err
  have s : 3*ε n<ν^4 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ee (by norm_num)) es
  rw [dif_pos s,dist_zero_right]
  let U := W n s
  let Z := mixedSlots (lagRow44 U false) (lagRow44 U (c n) ∘ y n) (H n s)
  let x : symmetricTensors (Jₙ n) (k+2+1) := ⟨symSlots Z,by
    intro σ v
    simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun q => Z (slotPerm q v))⟩
  have sz : layerSize x.val≤readingScale ν^3*L :=
    (triple_size196 p (a n) s (y n) (c n) (H n s)).trans
      (mul_le_mul_of_nonneg_left (mass s) (pow_nonneg (reading_scale_pos ν).le _))
  have q := source196 p (a n) s hn (η/n) hB hr (show 2≤k+2 by omega) sm x sz
  have avg := triple_mean196 p (a n) s (η/n) (y n) (c n) (H n s) hr hc
    (fun r h => decay n (m n) asp _ (a n) ee s r h.1 (by rw [one_mul]; exact h.2.trans rn))
  have m₀ : layerSize (layerMean U R (η/n) x.val)≤D₀*L/Real.sqrt R :=
    avg.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mass s) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have time : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  have g := physical_read_bound p zero_le_one (a n) hn (η/n) s
    (show 0≤B*(n:ℝ) by positivity) (show k+2+1≤k+2+3 by omega) le_rfl sm
    (mean_sym196 p (a n) s (η/n) x (R:=R))
  have u := g.trans (mul_le_mul time (mul_le_mul_of_nonneg_left m₀ (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (layer_size_nonneg _)) (Real.sqrt_nonneg _))
  rw [←mul_div_assoc,←mul_div_assoc] at u
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add (q.trans_lt err) (u.trans_lt b)).trans_eq (add_halves δ))

include scale hd aspect in
/-- In (196) the finite offset expansion contributes bounded coefficients
and masks at the faces. Keep the bound on the unweighted tail explicitly. -/
theorem weighted_offset196 (hB : 0≤B) (η : ℝ)
    (y : ∀ n,Site n (m n) → Site n (m n)) (c : ℕ → Bool)
    (w : ∀ n,3*ε n<ν^4 → Site n (m n) → ℂ)
    (H : ∀ n,3*ε n<ν^4 → Site n (m n) → ComplexSlots (SlabCoord (Site n (m n))) k)
    {D₁ L : ℝ} (hp : 0≤D₁)
    (weight : ∀ᶠ n in atTop,∀ s,(∀ i,‖w n s i‖≤D₁) ∧
      (∑ i,cMass (H n s i))/slabVolume n (m n)≤L) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let U := W n s
      let X := symSlots (mixedSlots (lagRow44 U false) (lagRow44 U (c n) ∘ y n)
        (fun i => w n s i • H n s i))
      sourceRead ν 1 (ε n) (B*n) (η/n) (physicalGrade p zero_le_one (a n) U X)
      else 0) atTop (𝓝 0) := by
  refine fixed_offset196 p a scale hd aspect hB η y c (fun n s i => w n s i • H n s i)
    (L:=D₁*Real.sqrt L) ?_
  filter_upwards [weight] with n h
  intro s
  have b : stack194 (fun i => layerSize (H n s i))≤Real.sqrt L :=
    Real.le_sqrt_of_sq_le ((stack_layer194 (H n s)).trans_le (h s).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b hp)
  rw [←stack_mul194 hp]
  apply stack_mono194 (fun _ => layer_size_nonneg _)
  intro i
  rw [smul_layer_size]
  exact mul_le_mul_of_nonneg_right ((h s).1 i) (layer_size_nonneg _)

end
end SlabHeat3D.EulerSum
