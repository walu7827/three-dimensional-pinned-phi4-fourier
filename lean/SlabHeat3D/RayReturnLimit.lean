import SlabHeat3D.RayFrozenRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))

def RaySourceError {ν : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (B L η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    {κ : Type} [Fintype κ] (Q : κ → SlabMode) (r : ℝ) : Prop :=
  ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
    let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
    let T := B*n
    let H := integratedHessian (Ioc 0 (min L T)) (fourthOutput U (F n U)) (η/n)
    hsDistance H (slabQuantize Q)<r ∧
    ‖sourceRead ν 1 (ε n) T (η/n) (cutReturn U (F n U) (min L T) 0 (η/n))-
      sourceRead ν 1 (ε n) T (η/n) (fourthWick U (slabQuantize Q))‖<r

/-- A common sequence for the full matrix, frozen Wick pairing and
physical source. The accuracy index is fixed before the board size varies. -/
def RayShortReturn {ν : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (B L η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    (f : Sym) : Prop :=
  ∃ (κ : ℕ → Type) (_ : ∀ j,Fintype (κ j)) (Q : ∀ j,κ j → SlabMode),
    (∀ j a,∃ p : ℤ,∃ c : ℂ,∀ y,(Q j a).coeff y=c*fourier p (unitAngle y)) ∧
    (∀ j x i k,slabSymbol (Q j) (reverseWave x) k i=slabSymbol (Q j) x i k) ∧
    RayFrozenRead m ν (shiftSpan B L) f Q ∧
    ∀ j,RaySourceError hν he B L η F (Q j) (1/((j:ℝ)+1))

theorem ray_return_limit {ν B L η : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (hm : Tendsto m atTop atTop)
    {F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ}
    {a : ℕ → Sym} {f : Sym}
    (h : RayMatrixLimit (shiftSpan B L) (fun n _ => a n) (fun _ => f))
    (prev : BareReturn hν he B L η F a) :
    RayShortReturn hν he B L η F f := by
  classical
  have step (j : ℕ) :
      ∃ u : ℕ,j≤u ∧ ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
        (∀ a,∃ p : ℤ,∃ c : ℂ,∀ y,(Q a).coeff y=c*fourier p (unitAngle y)) ∧
        (∀ x i k,slabSymbol Q (reverseWave x) k i=slabSymbol Q x i k) ∧
        (∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i k,
          ‖bareIntegralSymbol ν (shiftSpan B L) (a u) x i k-slabSymbol Q x i k‖<1/((j:ℝ)+1)) ∧
        RaySourceError hν he B L η F Q (1/((j:ℝ)+1)) := by
    have p : 0<1/((j:ℝ)+1) := by positivity
    obtain ⟨u,v,w⟩ := ((eventually_ge_atTop j).and (prev _ p)).exists
    obtain ⟨κ,fk,Q,c,s,e,_,r⟩ := w _ p
    exact ⟨u,v,κ,fk,Q,c,s,e,r⟩
  choose u hu z using step
  choose κ fk Q c s e r using z
  have v : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  exact ⟨κ,fk,Q,c,s,ray_frozen_read hm hν h Q s v e,r⟩

end
end SlabHeat3D
