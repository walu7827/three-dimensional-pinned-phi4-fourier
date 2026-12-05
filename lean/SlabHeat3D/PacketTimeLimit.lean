import SlabHeat3D.PacketTimeScale
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

/-- The o(1) from w=ℓa in (116), uniformly for the actual responses
on the boards satisfying (107). -/
theorem packet_time_scale (ν : ℝ) (hl : 0<ℓ) (hb : 0≤B)
    {ε : ℕ → ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    {ψ : ℝ → ℂ} (cp : Continuous ψ) {Y : ℝ → H} (i : IntegrableOn Y (Ioc 0 B))
    {r : ℝ} (rp : 0<r) :
    ∀ᶠ n : ℕ in atTop,∀ h : ℝ → H,h 0=0 →
      (∀ a b : ℝ,0≤a → 0≤b → ‖h b-h a‖≤responseCost ν ℓ*Real.sqrt |b-a|) →
      dist ((ε n:ℂ)^2*n*packetTimeRead ℓ B ψ Y h)
        (∫ w in Ioc 0 (ℓ*B),∫ b in Ioc 0 (ℓ*B),ψ (w+b)*responsePair (Y (w/ℓ)) (h b))<r := by
  obtain ⟨C,c,t⟩ := packet_time_bound ν hl cp i
  have e : Tendsto (fun n : ℕ => (ε n:ℂ)^2*n) atTop (𝓝 (ℓ:ℂ)) := by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,mul_comm]
      using (Complex.continuous_ofReal.tendsto ℓ).comp scale
  filter_upwards [(Metric.tendsto_nhds.mp e) _ (div_pos rp c)] with n d
  intro h h0 gap
  rw [←packet_time_change hl hb,dist_eq_norm,←sub_mul,norm_mul]
  rw [dist_eq_norm] at d
  exact (mul_le_mul_of_nonneg_left (t h h0 gap) (norm_nonneg _)).trans_lt ((lt_div_iff₀ c).mp d)

end
end SlabHeat3D
