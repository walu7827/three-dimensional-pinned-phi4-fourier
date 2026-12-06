import SlabHeat3D.PacketMirrorTest
import SlabHeat3D.LabelledDensityBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
variable {u : Fin (n+1) → ℂ}
open scoped Matrix MatrixOrder
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U

/-- R13 (111) for the R12 packet test. The physical reference path
and the original 1/n are retained. -/
theorem packet_bulk_input (u : N → ℂ) (a : PacketPoint → ℂ) (B η : ℝ) (x : Phase n M) :
    let f := fun t => portPhase (η/n) t*harmonicTransition U t (packetTest U u a) x
    IntegrableOn f (Ioc 0 (B*n)) ∧
    (n:ℂ)⁻¹*(∫ t in Ioc 0 (B*n),f t)=
      energyAppellTensor U ρ (halfSlots (bulkHessian U (packetHessian u a) B (η/n))) x :=
  harmonic_bulk_input hν hg he hs _ B η x

theorem packet_bulk_sixth {s : ℝ} (ht : 0≤s) (u : N → ℂ) (a : PacketPoint → ℂ) (B η : ℝ) :
    IsTopWickProjection U (secondCollision U (hartreeProfile n M hν hg he hs) (fun x =>
      (n:ℂ)⁻¹*(∫ t in Ioc 0 (B*n),portPhase (η/n) t*
        harmonicTransition U t (packetTest U u a) x)) s)
      (symSlots (labelledSixth U (bulkHessian U (packetHessian u a) B (η/n)) s)) :=
  bulk_sixth_projection hν hg he hs ht (H:=packetHessian u a) (packet_odd_symmetric _) B η

/-- R21 (181), (187). Constants precede the board, normalized
envelope, test symbol and clock. The matrix norm assumption on the
bulk test has been discharged using its scalar symbol bound. -/
theorem packet_density_bounds {B A H L G : ℝ} (hb : 0<B) (ha : 0≤A) (lp : 0≤L)
    (gp : 0≤G) (hp : 1≤H) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      densityCut n≤B*n ∧ ∀ M : ℕ,∀ [NeZero M],∀ x : InputBoard ν A H n M,∀ c : InputClock B L,
        ∀ u : Fin (n+1) → ℂ,cMass u=1 → ∀ a : PacketPoint → ℂ,Continuous a →
          (∀ p : PacketPoint,p.1 ∈ Icc (0:ℝ) 1 → ‖a p‖≤G) →
          TimeDensityBounds B n C (e n)
            (labelledDensity hν x c (bulkHessian
              (hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs)
              (packetHessian u a) B)) := by
  obtain ⟨C,cp,e,z,p⟩ := bulk_labelled_bounds hν hb ha lp gp hp
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [p] with n h
  refine ⟨h.1,?_⟩
  intro M inst x c u hu a ca ba
  exact h.2 M x c _ (packet_odd_symmetric _) (packet_hessian_bound hu ca gp ba)

end
end SlabHeat3D
