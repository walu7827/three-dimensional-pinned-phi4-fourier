import SlabHeat3D.FrequencyDomination
import SlabHeat3D.FrequencyPacketRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "G" => gibbs n M ν 1 e

def frequencyFourthRead (U : Root) (ν e B : ℝ) (A : ℝ → Quad) (η : ℝ) :=
  sourceRead ν 1 e (B*n) (η/n) (cutReturn U (A η) (B*n) 0 (η/n))

def frequencyFullRead (U : Root) (ν e B : ℝ) (A : ℝ → Quad) (η : ℝ) :=
  sourceRead ν 1 e (B*n) (η/n)
    (fourthWick U (fullReturnHessian U (A η) (B*n) (η/n)))

/-- Keep the original projection and both integrals. The plus sign in
the error is the negative collision term on the right of R13 (115). -/
def FrequencyProjection (U : Root) (c : Field n M) (ν e B : ℝ) (A : ℝ → Quad) (b : ℝ → ℂ)
    (u : Fin (n+1) → ℂ) (z : ℝ → H) (δ : ℝ) : Prop :=
  let l := fun η => b η*frequencyFullRead U ν e B A η
  let r := fun η => b η*frequencyPacketRead U ν e B u z η
  (∀ η,IsHarmonicTwo U
    (duhamelForce U c (B*n) (η/n) (fourthWick U (A η)))
    (fourthWick U (fullReturnHessian U (A η) (B*n) (η/n)))) ∧
  Integrable l ∧ Integrable r ∧ (∫ η,‖l η+r η‖)<δ ∧
    ‖(∫ η,l η)+(∫ η,r η)‖<δ

theorem frequency_board_bounds (hn : 0<n) (hb : 0≤B)
    {A : ℝ → Quad} (m : ∀ i j,Measurable (fun η => A η i j))
    {D : ℝ} (d : 0≤D) (w : ∀ η,ReturnWindow W (A η) (B*n) D)
    {u : Fin (n+1) → ℂ} (hu : cMass u=1)
    {z : ℝ → H} (c : Continuous z) {R : ℝ} (r : ∀ η,‖z η‖≤R) :
    let l := frequencyFourthRead W ν e B A
    let v := frequencyPacketRead W ν e B u z
    Measurable l ∧ Measurable v ∧
      (∀ η,‖l η‖≤returnTailCost ν B D 0) ∧
      (∀ η,‖v η‖≤shortSourceCost ν B*(Real.sqrt 2*R)) := by
  refine ⟨return_tail_measurable p he s m _ _,frequency_packet_measurable p he s B u c,
    fun η => ?_,fun η => ?_⟩
  · exact return_read_matrix p he s hn hb
      (by positivity : 0≤13*D*(1+(0:ℝ))^(-((1:ℝ)/13))) ((w η).2 0 le_rfl _) _
  · exact (frequency_packet_bound p he s hn hb hu z η).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r η) (Real.sqrt_nonneg _))
        (short_source_cost_nonneg _ _))

theorem frequency_board_projection (U : Root) (c : Field n M) (ν e B : ℝ)
    (A : ℝ → Quad) (b : ℝ → ℂ) (u : Fin (n+1) → ℂ) (z : ℝ → H) (δ : ℝ)
    (h : ∀ η,IsHarmonicTwo U (duhamelForce U c (B*n) (η/n) (fourthWick U (A η)))
      (fourthWick U (fullReturnHessian U (A η) (B*n) (η/n))))
    (i : Integrable (fourthSourceError U ν e B A b))
    (v : (∫ η,‖fourthSourceError U ν e B A b η‖)<δ/2)
    (j : Integrable (fun η => b η*frequencyFourthRead U ν e B A η))
    (k : Integrable (fun η => b η*frequencyPacketRead U ν e B u z η))
    (t : (∫ η,‖b η*(frequencyFourthRead U ν e B A η+frequencyPacketRead U ν e B u z η)‖)<δ/2) :
    FrequencyProjection U c ν e B A b u z δ := by
  let F := fourthSourceError U ν e B A b
  let L := fun η => b η*frequencyFullRead U ν e B A η
  let R := fun η => b η*frequencyPacketRead U ν e B u z η
  let Y := fun η => b η*(frequencyFourthRead U ν e B A η+frequencyPacketRead U ν e B u z η)
  have a : Integrable L := by
    convert i.add j using 1
    funext η
    simp only [L,Pi.add_apply,fourthSourceError,frequencyFullRead,frequencyFourthRead,
      cutReturn,mul_sub,sub_add_cancel]
  have y : Integrable Y := by simpa only [Y,mul_add,Pi.add_def] using j.add k
  have q (η) : L η+R η=F η+Y η := by
    simp only [L,R,F,Y,fourthSourceError,frequencyFullRead,frequencyFourthRead,cutReturn]
    ring
  have g : (∫ η,‖L η+R η‖)<δ := by
    refine (integral_mono (a.add k).norm (i.norm.add y.norm)
      (fun η => (congrArg norm (q η)).trans_le (norm_add_le _ _))).trans_lt ?_
    simp only [Pi.add_apply]
    rw [integral_add i.norm y.norm]
    exact (add_lt_add v t).trans_eq (add_halves δ)
  refine ⟨h,a,k,g,?_⟩
  rw [←integral_add a k]
  exact (norm_integral_le_integral_norm _).trans_lt g

end
end SlabHeat3D
