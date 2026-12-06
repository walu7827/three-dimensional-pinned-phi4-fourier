import SlabHeat3D.FaceWeight
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

/-- Uniformity is only needed on the original compact window.
N=n+1 in the quadratic prefactor, n in the angular density. -/
theorem face_slope_limit (ℓ α δ B : ℝ) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop,∀ h ∈ Icc δ B,
      ‖-((ε n:ℂ)^2*((n:ℂ)+1))*tentSlope ℓ (α*ε n^2*n) h-faceSlope ℓ α h‖<r := by
  let F := fun q : ℝ × ℝ => fun h => -(q.1:ℂ)*tentSlope ℓ q.2 h-faceSlope ℓ α h
  have c : Continuous (fun x : (ℝ × ℝ) × ℝ => ‖F x.1 x.2‖) := by
    unfold F faceSlope tentSlope
    fun_prop
  have e : ∀ᶠ q : ℝ × ℝ in 𝓝 (ℓ,α*ℓ),∀ h ∈ Icc δ B,‖F q h‖<r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro h _
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa [F,faceSlope] using hr))
  have t : Tendsto (fun n : ℕ => α*ε n^2*n) atTop (𝓝 (α*ℓ)) :=
    (scale.const_mul α).congr (fun n => by ring)
  filter_upwards [((clock_size_factor he scale).prodMk_nhds t).eventually e] with n h
  simpa only [F,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_one] using h

end
end SlabHeat3D
