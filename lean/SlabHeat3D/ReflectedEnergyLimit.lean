import SlabHeat3D.EndpointInput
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

variable {ι : Type*} [Fintype ι]

private theorem error_majorant (a : Bool → ℂ) (M : Bool → Bool → ℂ)
    {K : ℝ} (h : ∀ s,‖a s‖≤K) :
    (∑ i,∑ j,‖polarSymbol a i j-M i j‖^2)≤4*K^2+2*(∑ i,∑ j,‖M i j‖^2) := by
  have e (z w : ℂ) : ‖z-w‖^2≤2*‖z‖^2+2*‖w‖^2 := by
    have t := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
    nlinarith [sq_nonneg (‖z‖-‖w‖)]
  calc
    _ ≤ ∑ i,∑ j,(2*‖polarSymbol a i j‖^2+2*‖M i j‖^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => e _ _
    _ ≤ _ := by
      simp only [sum_add_distrib,←mul_sum,polar_symbol_energy]
      rw [Fintype.sum_bool]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) (h true) 2,
        pow_le_pow_left₀ (norm_nonneg _) (h false) 2]

/-- Take the input approximation limit in the full two-branch error from
R6 (51). The fixed comparison polynomial stays inside the difference. -/
theorem reflected_energy_limit {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) (η : ℝ)
    {F : ℕ → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (c : ∀ n,Continuous (F n)) {C : ℝ} (b : ∀ n x,‖F n x‖≤C)
    (l : ∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 → Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (P : ι → SlabMode) (ip : Integrable (matrixEnergyDensity (slabSymbol P)) frameLaw)
    (i : ∀ n,Integrable (matrixEnergyDensity (fun x u v =>
      branchMatrix (reflectedBulkSymbol ν B η (F n)) x u v-slabSymbol P x u v)) frameLaw) :
    let D := fun g x u v => branchMatrix (reflectedBulkSymbol ν B η g) x u v-slabSymbol P x u v
    Integrable (matrixEnergyDensity (D f)) frameLaw ∧
      Tendsto (fun n => matrixSymbolEnergy (D (F n))) atTop (𝓝 (matrixSymbolEnergy (D f))) := by
  intro D
  let G := fun q => 4*(B*C)^2+2*matrixEnergyDensity (slabSymbol P) q
  have ig : Integrable G frameLaw := (integrable_const _).add (ip.const_mul _)
  have a : ∀ᵐ q ∂frameLaw,
      (∀ n,‖matrixEnergyDensity (D (F n)) q‖≤G q) ∧
      Tendsto (fun n => matrixEnergyDensity (D (F n)) q) atTop
        (𝓝 (matrixEnergyDensity (D f) q)) := by
    filter_upwards [frame_interior,frame_nongrazing] with q h v
    rcases q with ⟨w,X,y,z⟩
    obtain ⟨k,e,hk⟩ := v
    change (k:WaveCircle)=w at e
    subst w
    let x := framePoint ((k:WaveCircle),X,y,z)
    have r (g s) : branchAmplitude (reflectedBulkSymbol ν B η g) x s=
        endpointFourier ν B η g X k x.2.2.1 x.2.2.2 s :=
      reflected_bulk_branch _ _ _ _ _ _ _ _ _
    constructor
    · intro n
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤matrixEnergyDensity _ _ from
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
      apply error_majorant
      intro s
      rw [r]
      exact endpoint_integral_bound hν h.1 hk _ _ _ η hb (fun t _ => b n t)
    · apply tendsto_finset_sum
      intro u _
      apply tendsto_finset_sum
      intro v _
      apply Tendsto.pow
      apply Tendsto.norm
      apply Tendsto.sub_const
      unfold branchMatrix polarSymbol
      apply tendsto_finset_sum
      intro s _
      apply Tendsto.mul_const
      apply Tendsto.mul_const
      exact (show Tendsto (fun n => branchAmplitude (reflectedBulkSymbol ν B η (F n)) x s) atTop
          (𝓝 (branchAmplitude (reflectedBulkSymbol ν B η f) x s)) from by
        simp_rw [r]
        exact endpoint_input_limit hν h.1 hk _ _ s B η c b l)
  have m := fun n => (i n).aestronglyMeasurable
  exact ⟨ig.mono' (aestronglyMeasurable_of_tendsto_ae _ m (a.mono fun _ h => h.2))
    (a.mono fun _ h => le_of_tendsto h.2.norm (Eventually.of_forall h.1)),
    tendsto_integral_of_dominated_convergence G m ig (fun n => a.mono fun _ h => h.1 n)
      (a.mono fun _ h => h.2)⟩

end
end SlabHeat3D
