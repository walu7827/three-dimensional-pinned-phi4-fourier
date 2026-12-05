import SlabHeat3D.ForwardCollision
import SlabHeat3D.PacketTimeLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)

variable {n M : ℕ} [NeZero M] {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)

/-- R13 §5, before multiplying by ε²n. Both z and the time integrand
now come from the same reflected packet and the original A₃. -/
theorem forward_packet_kernel (hl : 0<ℓ) (hb : 0≤B) {u : Fin (n+1) → ℂ} (hu : cMass u=1)
    (g : C(PacketPoint,ℂ)) {z : ℝ → H}
    (hz : ∀ η,BarePositionAction ν p (reflectedBulkSymbol ν B η g) (z η))
    {ψ : ℝ → ℂ} (cp : ContDiff ℝ ∞ ψ) (sp : tsupport ψ ⊆ Ioo 0 (ℓ*B))
    {β : 𝓢(ℝ,ℂ)} (inv : ∀ t,0≤t → (∫ η,β η*portPhase η t)=sourceTimeTest ℓ B ψ t) :
    let h := responseVector (M:=M) p he s hn hl hu
    let v := responseVelocity (M:=M) (ℓ:=ℓ) p he s u
    let c := fun η => β η*responseTransform ℓ B η v (z η)
    let y := fun a => ∫ b in Ioc 0 (ℓ*B),ψ (ℓ*a+b)*responsePair (forwardCollision p g a) (h b)
    Integrable c ∧ IntegrableOn y (Ioc 0 B) ∧
      (∫ η,c η)=packetTimeRead ℓ B ψ (forwardCollision p g) h := by
  have t := response_packet_kernel (M:=M) p he s hn hl hb hu cp sp inv
    (forward_collision_integrable p B g)
  have eq : z=(fun η => ∫ a in Ioc 0 B,portPhase η a • forwardCollision p g a) :=
    funext fun η => forward_collision_fourier p hb η g (hz η)
  rw [eq]
  exact t

theorem packet_move_collision {x a H₀ c t : ℂ} {r : ℝ}
    (d : dist x (a*(H₀-c))<r/2) (v : dist (a*c) t<r/2) :
    dist (x+t) (a*H₀)<r := by
  rw [dist_eq_norm] at d v ⊢
  rw [show x+t-a*H₀=(x-a*(H₀-c))-(a*c-t) by ring]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end
end SlabHeat3D
