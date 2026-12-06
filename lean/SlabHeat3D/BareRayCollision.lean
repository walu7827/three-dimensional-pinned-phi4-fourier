import SlabHeat3D.BareFormLimit
import SlabHeat3D.BareInputPass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "Entries" => Bool → Bool → PacketPoint → ℂ

theorem bare_ray_collision (p : 0<ν) {F : Entries} {f : Fn}
    (h : ∀ L : ℝ,RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      (∫ t in Ioi (0:ℝ),bareInfiniteWork ν (scalarPolynomial T) f X t)=
      regularCollisionForm ν p (fun k => scalarPolynomial T (X,k)) (fun k => f (X,k)) := by
  filter_upwards [bare_input_l2 (h 0),bare_input_work p h] with X v w
  intro ι fi T
  have u : Continuous (fun k : SlabWave => scalarPolynomial T (X,k)) :=
    (scalar_polynomial_cont T).comp (continuous_const.prodMk continuous_id)
  have c (j) : Continuous (fun k : SlabWave => scalarPolynomial (bareRayModes F j) (X,k)) :=
    (scalar_polynomial_cont _).comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,b⟩ := v
  have a := bare_input_integral p u c b (w T)
  obtain ⟨r,q,_,z⟩ := b
  have i := u.memLp_of_hasCompactSupport (μ:=waveLaw) (p:=2) (HasCompactSupport.of_compactSpace _)
  exact tendsto_nhds_unique (a.congr (fun j => bare_continuous_collision p u (c j)))
    (bare_form_limit p i q r z)

def bareTimeDiagonal (ν L : ℝ) (f : Fn) (X : ℝ) (k : SlabWave) :=
  ∫ t in Ioc 0 L,bareDiagonal ν (branchMatrix f) t (X,k)

def BarePolynomialError (ν : ℝ) (p : 0<ν) (C L : ℝ) (f : Fn) : Prop :=
  ∀ᵐ X ∂cellLaw,MemLp (fun k => f (X,k)) 2 waveLaw ∧
    ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      let h := fun k : SlabWave => scalarPolynomial T (X,k)
      ‖(∫ k,h k*bareTimeDiagonal ν L f X k ∂waveLaw)+
        regularCollisionForm ν p h (fun k => f (X,k))‖≤
        C*(1+L)^(-(1:ℝ)/6)*Real.sqrt (∫ k,‖h k‖^2 ∂waveLaw)*
          Real.sqrt (∫ k : SlabWave,‖f (X,k)‖^2 ∂waveLaw)

/-- The estimate immediately before unit-ball duality in R9 (80). -/
theorem bare_polynomial_error (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ (F : Entries) (f : Fn),
      (∀ L : ℝ,RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
        (fun _ => branchMatrix f)) → ∀ L : ℝ,0≤L → BarePolynomialError ν p C L f := by
  obtain ⟨C,b,a⟩ := bare_ray_tail p
  refine ⟨C,b,?_⟩
  intro F f h L q
  have t := a (fun n => n+1) (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id) F f h L q
  unfold BareTailRead at t
  unfold BarePolynomialError
  filter_upwards [t,bare_ray_collision p h] with X u e
  refine ⟨u.1,?_⟩
  intro ι fi T
  dsimp only
  rw [←e T]
  exact (u.2 T).2

end
end SlabHeat3D
