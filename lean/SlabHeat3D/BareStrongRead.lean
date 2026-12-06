import SlabHeat3D.BareCollisionOperator
import SlabHeat3D.BareWaveDual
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

open scoped InnerProductSpace
local notation "Entries" => Bool → Bool → PacketPoint → ℂ

/-- R9 (80) on the frozen wave space, for the actual input. -/
def BareStrongRead (ν : ℝ) (p : 0<ν) (C L : ℝ) (f : Fn) : Prop :=
  ∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => f (X,k)) 2 waveLaw,
    ∃ d : MemLp (bareTimeDiagonal ν L f X) 2 waveLaw,
      ‖d.toLp _+bareCollisionOperator ν p (u.toLp _)‖≤C*(1+L)^(-(1:ℝ)/6)*‖u.toLp _‖

theorem bare_strong_read (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ (F : Entries) (f : Fn),
      (∀ L : ℝ,RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
        (fun _ => branchMatrix f)) → ∀ L : ℝ,0≤L → BareStrongRead ν p C L f := by
  obtain ⟨C,cp,b⟩ := bare_polynomial_error p
  refine ⟨C,cp,?_⟩
  intro F f h L q
  have a := b F f h L q
  unfold BarePolynomialError at a
  unfold BareStrongRead
  filter_upwards [a,bare_diagonal_mem p (h L)] with X e d
  obtain ⟨u,v⟩ := e
  refine ⟨u,d,?_⟩
  rw [←bare_star_norm]
  apply bare_wave_dual X _ (by positivity)
  intro ι fi T w
  have add (x y : Lp ℂ 2 waveLaw) : star (x+y)=star x+star y := map_add bareWaveConj x y
  rw [add,inner_add_left,bare_operator_inner p w u,bare_bilinear_test]
  have eq : (∫ k,scalarPolynomial T (X,k)*d.toLp _ k ∂waveLaw)=
      ∫ k,scalarPolynomial T (X,k)*bareTimeDiagonal ν L f X k ∂waveLaw := by
    apply integral_congr_ae
    filter_upwards [d.coeFn_toLp] with k r
    rw [r]
  rw [eq]
  have z := v T
  dsimp only at z
  rw [←wave_norm_square w,←wave_norm_square u,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_right_comm _ ‖w.toLp _‖] at z
  exact z

/-- The same constant is chosen before the cutoff L and before the
face parameters or the reflected packet. -/
theorem bare_physical_strong (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ L : ℝ,0≤L →
      (∀ ℓ η : ℝ,BareStrongRead ν p C L (fun x => faceImpactSymbol ν ℓ η ℓ x true)) ∧
      (∀ B : ℝ,0≤B → ∀ (η : ℝ) (g : C(PacketPoint,ℂ)),
        BareStrongRead ν p C L (reflectedBulkSymbol ν B η g)) := by
  obtain ⟨C,cp,b⟩ := bare_strong_read p
  refine ⟨C,cp,fun L q => ⟨fun ℓ η => ?_,fun B hb η g => ?_⟩⟩
  · refine b (faceMatrixEntry ν ℓ η ℓ) _ ?_ L q
    intro t
    rw [←ray_face_branch]
    exact ray_face_input p ℓ η t
  · exact b (bulkEntry ν B η g) _ (fun t => ray_bulk_input p hb η t g) L q

end
end SlabHeat3D
