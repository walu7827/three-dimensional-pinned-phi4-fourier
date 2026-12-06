import SlabHeat3D.SourceTraceError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

/-- Uniform in the Fourier variable, for the subsequent integration against β. -/
theorem source_trace_bound {u : N → ℂ} (hu : cMass u=1)
    {f : PacketPoint → ℂ} (c : Continuous f) {G : ℝ}
    (b : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤G) (ξ : ℝ) :
    ‖reversedQuadraticTrace (faceHessian W ξ) (packetHessian u f)‖≤G/2 := by
  rw [source_trace_frame hν he hs ξ u c,norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  rw [div_mul_eq_mul_div,one_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [sampledSource] using norm_integral_le_of_norm_le_const (μ:=frameLaw)
    (Eventually.of_forall (sampled_source_bound b hu
      (face_hessian_bound hν unitSpring he hs ξ (n:=n) (M:=M))))

section
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
include scale hl

include hm
/-- R13 after (113), the quadratic trace at one fixed macroscopic frequency. -/
theorem source_trace_limit (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {f : PacketPoint → ℂ} (c : Continuous f) (η : ℝ) :
    Tendsto (fun n => reversedQuadraticTrace (faceHessian (U n) (η/n))
      (packetHessian (wrappedWindow g n) f)) atTop (𝓝 (backwardSource ν ℓ η f)) := by
  obtain ⟨G,b⟩ := packet_symbol_bounded c
  let A := fun n => faceHessian (U n) (η/n)
  let F := faceImpactSymbol ν ℓ η ℓ
  let R := fun n => sampledSource (wrappedWindow g n) (A n) f
  let Y := fun n => sampledImpact n (m n) f F
  let Z := fun q : FrameSpace => ∑ s,f (branchPoint s q.1 q.2)*F (framePoint q) (!s)
  have my (n) : Measurable (Y n) := sampled_impact_measurable hν ℓ η c
  have by' (n) : ∀ᵐ q ∂frameLaw,‖Y n q‖≤G :=
    Eventually.of_forall (sampled_impact_bound b hν ℓ η)
  have t : Tendsto (fun n => ∫ q,Y n q ∂frameLaw) atTop (𝓝 (∫ q,Z q ∂frameLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => G)
      (fun n => (my n).aestronglyMeasurable) (integrable_const _) by' ?_
    filter_upwards [packet_sample_limit hm c] with q h
    exact tendsto_finset_sum _ fun s _ => (h s).mul_const _
  obtain ⟨i,e⟩ := source_frame_limit hν he hs scale hl hm g hg η
  have d : Tendsto (fun n => (∫ q,R n q ∂frameLaw)-(∫ q,Y n q ∂frameLaw)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    let δ := r/4
    have hd : 0<δ := by positivity
    have a := (e.const_mul (G^2/δ)).const_add (2*δ)
    rw [mul_zero,add_zero] at a
    filter_upwards [wrapped_unit g hg,i,a.eventually_lt_const (show 2*δ<r by unfold δ; linarith)]
      with n hu ie h
    have ir : Integrable (R n) frameLaw := Integrable.of_bound
      (sampled_source_measurable _ _ c).aestronglyMeasurable G
      (Eventually.of_forall (sampled_source_bound b hu (face_hessian_bound hν unitSpring (he n) (hs n) _)))
    have iy := Integrable.of_bound (my n).aestronglyMeasurable G (by' n)
    rw [dist_zero_right,←integral_sub ir iy]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le
      ((integrable_const (2*δ)).add (ie.const_mul (G^2/δ)))
      (Eventually.of_forall (sampled_trace_error b hu (A n) F hd))) ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (ie.const_mul _),integral_const,integral_const_mul]
    simpa using h
  have v := (d.add t).const_mul (1/2:ℂ)
  rw [zero_add] at v
  rw [←backward_source_branches hν ℓ η c]
  refine v.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [sub_add_cancel,source_trace_frame hν (he n) (hs n) _ _ c]
  rfl
end

end
end SlabHeat3D
