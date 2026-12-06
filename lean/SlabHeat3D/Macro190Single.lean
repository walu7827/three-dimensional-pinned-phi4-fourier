import SlabHeat3D.Macro190Clock
import SlabHeat3D.Macro190Input
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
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
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}

include scale hd aspect
theorem face190 (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,densityCut n≤B*n ∧ ∀ s : 3*ε n<ν^4,
        Bounds190 p (a n) s B C (e n)
          (fun η => faceAngularDensity n (α*ε n^2) δ B η • faceHessian (W n s) (η/n)) := by
  obtain ⟨H,k,t⟩ := board190_scale a scale
  obtain ⟨L,u,b⟩ := face190_clock scale ha d hB
  obtain ⟨C,cp,e,z,r⟩ := face_labelled_bounds p (d.trans_le hB) hd u k
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [t,aspect,r,eventually_gt_atTop 0] with n size ar j hn
  refine ⟨j.1,fun s => ?_⟩
  let x : InputBoard ν D H n (m n) := ⟨ar,ε n,a n,size,s⟩
  obtain ⟨c,eq⟩ := b n
  rw [←eq]
  exact face190_input p x c hn (d.le.trans hB) (j.2 _ x c)

include hg hl in
theorem packet190 (hb : 0<B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (inv : MatchesTime ℓ B β) (u : FixedProduct (ℓ*B)) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
        Bounds190 p (a n) s B C (e n)
          (fun η => β u η • productInput (W n s) (wrappedWindow g n) B η u) := by
  obtain ⟨H,k,t⟩ := board190_scale a scale
  obtain ⟨L,lp,c,eq⟩ := packet190_clock hl hb.le β inv u
  let f := parityPolynomial u.poly
  obtain ⟨G,b⟩ := packet_symbol_bounded f.continuous
  obtain ⟨C,cp,e,z,r⟩ := packet_density_bounds p hb hd lp (abs_nonneg G) k
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [t,aspect,r,eventually_gt_atTop 0,wrapped_unit g hg] with n size ar j hn unit
  intro s
  let x : InputBoard ν D H n (m n) := ⟨ar,ε n,a n,size,s⟩
  rw [←eq]
  exact packet190_input p x c hn hb.le _ f (j.2 _ x c _ unit _ f.continuous
    (fun y hy => (b y hy).trans (le_abs_self G)))

end
end SlabHeat3D.EulerSum
