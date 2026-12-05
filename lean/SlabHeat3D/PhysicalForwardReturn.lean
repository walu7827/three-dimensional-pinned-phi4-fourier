import SlabHeat3D.ForwardPacketKernel
import SlabHeat3D.JointCollisionPair
import SlabHeat3D.ForwardLagRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

/-- R13 (116) at total test time, after moving A₃ to
the response slot. Only the original high return remains
on the right. The response and the test are fixed independently of r. -/
theorem packet_forward_return
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
    (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B)) :
    ∃ β : 𝓢(ℝ,ℂ),(∀ a,0≤a → (∫ η,β η*portPhase η a)=sourceTimeTest ℓ B ψ a) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ∃ hn : 0<n,∃ hu : cMass (wrappedWindow g n)=1,
        let u := wrappedWindow g n
        let h := responseVector (M:=m n) p (he n) s hn hl hu
        let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
        let A := fun η : ℝ => bulkHessian (U n s) (packetHessian u f) B (η/n)
        let high := fun η => β η*sourceRead ν 1 (ε n) (B*n) (η/n)
          (highReturn (U n s) (C₀ n s) (A η) (B*n) (η/n))
        let left := fun t => ψ t*(((∫ x,f x*h t x ∂cellLaw.prod waveLaw)-
          zeroCollisionPair ν ℓ t f)+(∫ w in Ioc 0 t,
            responsePair (forwardClass ν f (w/ℓ)) (jointCollision p (h (t-w)))))
        IsSlabResponse (U n s) ν (ε n) ℓ u h v ∧
        (∀ η,ReturnProjection (U n s) (C₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
        IntegrableOn left (Ioc 0 (ℓ*B)) ∧
        dist (∫ t in Ioc 0 (ℓ*B),left t) ((ε n:ℂ)^2*n*(∫ η,high η))<r := by
  obtain ⟨z,_,_,hz,β,inv,t⟩ := packet_response_return p he scale hl hr aspect hb g hg f hf cp sp
  refine ⟨β,inv,fun r rp => ?_⟩
  filter_upwards [t _ (half_pos rp),packet_time_scale ν hl hb scale cp.continuous
    (forward_collision_integrable p B f) (half_pos rp)] with n q d
  obtain ⟨s,hn,hu,q⟩ := q
  obtain ⟨h,proj,i,_,err⟩ := q
  have k := (forward_packet_kernel (M:=m n) p (he n) s hn hl hb hu f hz cp sp inv).2.2
  obtain ⟨j,l⟩ := forward_lag_read p hl hb f cp.continuous sp h.2.1 h.1
  refine ⟨s,hn,hu,h,proj,i,j,?_⟩
  dsimp only at l ⊢
  rw [l]
  apply packet_move_collision err
  dsimp only at k
  rw [k]
  have bound := d _ h.1 h.2.2.2.2.1
  simp only [forwardCollision,joint_collision_exchange] at bound
  exact bound

end
end SlabHeat3D
