import SlabHeat3D.ResponseTransform
import SlabHeat3D.ResponseTimeKernel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "G" => gibbs n M ν 1 e
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

/-- R13 (116) at propagation time a. This identity is used for
f = A₃ V₀(ℓa)g. Both integrals have the original positive phase. -/
theorem response_shift (hl : 0<ℓ) (hb : 0≤B) {u : N → ℂ} (hu : cMass u=1)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    {β : 𝓢(ℝ,ℂ)} (inv : ∀ t,0≤t → (∫ η,β η*portPhase η t)=sourceTimeTest ℓ B ψ t)
    {a : ℝ} (ha : 0≤a) (f : H) :
    let v := responseVelocity (M:=M) (ℓ:=ℓ) p he s u
    let h := responseVector (M:=M) p he s hn hl hu
    let y := fun η => β η*portPhase η a*responseTransform ℓ B η v f
    Integrable y ∧ (∫ η,y η)=∫ b in Ioc 0 (ℓ*B),ψ (ℓ*a+b)*responsePair f (h b) := by
  intro v h y
  let Q := fourthWick W (responseMatrix u f)
  have m : MemLp Q 2 G := temperate_complex_mem p zero_le_one he (energy_tensor_growth _ _ _)
  have c : Continuous (fun t => responsePair f (v t)) := by
    unfold v
    simp_rw [response_velocity_pair p he s hn]
    exact response_rate_cont p he hn m
  obtain ⟨i,_,t⟩ := response_time_kernel (B:=B) hl ha β.integrable inv c
  refine ⟨i,t.trans ((response_test_parts hl hb ha cp sp c).trans ?_)⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b g
  refine congrArg (ψ (ℓ*a+b) * ·) ?_
  unfold v h
  simp_rw [response_velocity_pair p he s hn]
  exact (response_primitive p he hn hl g.1.le m).symm.trans
    (response_vector_pair p he s hn hl hu g.1.le f).symm

end
end SlabHeat3D
