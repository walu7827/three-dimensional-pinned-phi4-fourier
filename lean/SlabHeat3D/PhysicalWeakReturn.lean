import SlabHeat3D.SlabWeakPair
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

/-- R13 (116) for the actual product tests on the ambient joint space.
Restriction to the paper's symmetry subspace is a separate step. -/
theorem packet_weak_return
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
        let φ := (slab_product_mem (ℓ*B) cp.continuous f).toLp _
        let y := (slab_weak_mem p ℓ B
          (response_vector_cont (M:=m n) p (he n) s hn hl hu)).toLp _
        IsSlabResponse (U n s) ν (ε n) ℓ u h v ∧
        (∀ η,ReturnProjection (U n s) (C₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
        dist (slabTimePair φ y) ((ε n:ℂ)^2*n*(∫ η,high η))<r := by
  obtain ⟨β,inv,t⟩ := packet_forward_return p he scale hl hr aspect hb g hg f hf cp sp
  refine ⟨β,inv,fun r rp => ?_⟩
  filter_upwards [t r rp] with n q
  obtain ⟨s,hn,hu,h,proj,i,_,err⟩ := q
  refine ⟨s,hn,hu,h,proj,i,?_⟩
  dsimp only
  rw [slab_weak_pair p hl B f cp.continuous h.2.1]
  exact err

end
end SlabHeat3D
