import SlabHeat3D.Return42Limit
import SlabHeat3D.Return42Measurable
import SlabHeat3D.FaceQuadraticReturn
import SlabHeat3D.PacketQuadraticReturn
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

variable {ν ℓ L A : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ}
  (p : 0<ν) (he : ∀ n,0≤e n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
  (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)
local notation "W" => fun n (s : 3*e n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s

/-- Use zero only outside the domain of the Hartree root. Along the
paper's sequences every sufficiently large board is in that domain. -/
def board42 (L : ℝ) (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → ℝ →
      SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ) (n : ℕ) (η : ℝ) :=
  if s : 3*e n<ν^4 then
    read42 (W n s) ν (e n) (L*n) (η/n)
      (forceDiagonal (W n s) (fourthWick (W n s) (F n (W n s) η)))
  else 0

/-- Identify the quantity in (122) on the original board. The
subtracted second projection is exactly the one in R13 (115). -/
theorem board42_actual (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → ℝ →
      SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ)
    (hl : 0≤L) {n : ℕ} (hn : 0<n) (s : 3*e n<ν^4) (η : ℝ) :
    let V := W n s
    let c := hartreeProfile n (m n) p zero_le_one (he n) s
    let d := forceDiagonal V (fourthWick V (F n V η))
    let T := L*n
    let ξ := η/n
    let r := sourceRead (n:=n) (M:=m n) ν 1 (e n) T ξ
    let g := fun t => portPhase ξ t*r (output42 V d t)
    IntegrableOn g (Ioc 0 T) ∧
    board42 p he L F n η=(∫ t in Ioc 0 T,g t) ∧
    board42 p he L F n η=r (returnClock V c T ξ (fourthWick V (returnInputMatrix V d))-
      fourthWick V (returnSiteMatrix V (returnDiagonal V d T ξ))) := by
  intro V c d T ξ r g
  have ht : 0≤T := by unfold T; positivity
  rw [board42,dif_pos s]
  exact ⟨(output42_integral p (he n) s d T ξ (oscillatory_reads p (he n) hn ht ξ)).1,
    rfl,read42_clock p (he n) s hn ht ξ d⟩

/-- Original fixed-frequency convergence, uniform growth for domination,
and vanishing of the absolute frequency integral for the given weight. -/
def Vanishes42 (f b : ℕ → ℝ → ℂ) : Prop :=
  (∀ η,Tendsto (fun n => f n η) atTop (𝓝 0)) ∧
  (∃ D : ℝ,0≤D ∧ ∀ᶠ n in atTop,∀ η,‖f n η‖≤D*(1+|η|)) ∧
  (∀ᶠ n in atTop,Integrable (fun η => b n η*f n η)) ∧
  Tendsto (fun n => ∫ η,‖b n η*f n η‖) atTop (𝓝 0)

theorem time_mass42 {n : ℕ} (hn : 0<n) (hl : 0≤L) {r η : ℝ}
    (h : r≤(1+|η|)/n) : L*n*r≤L*(1+|η|) := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' np).mp h) hl

end
end SlabHeat3D.EulerSum
