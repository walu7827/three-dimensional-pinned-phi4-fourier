import SlabHeat3D.Top210Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

variable (hl : 0<ℓ)

include scale hd aspect hl in
/-- The constant multiplying the summable majorant is common to all
cutoffs. For each cutoff the board threshold may depend on it. -/
theorem board_bound210 (hb : 0<B) :
    ∃ u : ℕ → ℝ,Tendsto u atTop (𝓝 0) ∧ ∀ i,0≤u i ∧
      ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η (x : ComplexSlots (SlabCoord (Site n (m n))) 2),
        ‖omitted210 p (a n) s B η x i‖≤u i*layerSize x := by
  obtain ⟨H,hp,size⟩ := board190_scale a scale
  obtain ⟨E,c,ep,_,_,control⟩ := uniform_layer_control p (show 0≤B+1 by linarith) hd
  obtain ⟨K,kp,_,kernel⟩ := r22_kernel_decay (B:=B) p a scale hd aspect (by linarith)
  let C := 1+staticCost203 ν+6*K
  have cp : 1≤C := by unfold C; linarith [static_pos203 ν]
  let G := max (fullGradeExponent ν 1) (2*gradeExponent ν 1)
  refine ⟨fun i => Real.sqrt B*C*(3*growingMajorant (rate210 c) H i*Real.sqrt B),?_,fun i => ⟨?_,?_⟩⟩
  · have h := ((((growing_majorant_summable (rate210 c) hp).tendsto_atTop_zero.const_mul 3).mul_const
      (Real.sqrt B)).const_mul (Real.sqrt B*C))
    simpa only [mul_zero,zero_mul] using h
  · have := growing_majorant_nonneg (rate210 c) (zero_le_one.trans hp) i
    have := zero_le_one.trans cp
    positivity
  filter_upwards [eventually_gt_atTop 0,aspect,size,growing_coupling_small ep H,
    fixed_degree_small G H (i+2),fixed_degree_small (fullGradeExponent ν 1) H (i+1),
    growing_schedule hb,window_count_top.eventually (eventually_ge_atTop (i+1)),
    kernel,positive152 a scale hl,(coupling198 a scale).eventually_le_const zero_lt_one]
    with n hn ar t small budget sm sched le ker pos one
  intro s η x
  obtain ⟨_,km,_⟩ := ker
  refine omitted_bound210 p (a n) s B hn hb.le hp t cp
    (control n (m n) ar _ (a n) (small _ t) s)
    ((sched _ (memLp_const (1:ℂ))).shorten (by omega) (by omega))
    (show SourceDegreeBudget ν 1 (ε n) G (i+2) from
      ⟨le_max_left _ _,le_max_right _ _,budget _ t⟩) (sm _ t) ?_ η x
  simp only [old203,Nat.succ_ne_zero,↓reduceIte]
  have q := (static_matrix203 (n:=n) (M:=m n) p (a n) s pos).2
  have r := norm_le_norm_sub_add (-(star194 (W n s) ν (ε n)*(energyDriftMatrix (W n s))ᵀ))
    ((6:ℝ) • kernel197 (W n s) 0 false)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)] at r
  unfold C
  linarith [mul_le_of_le_one_left (static_pos203 ν) one]

end
end SlabHeat3D.EulerSum
