import SlabHeat3D.RayShortTime
import SlabHeat3D.WaveSlice
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- At almost every position the diagonal converges in wave L².
In the Wick identity the board size goes to infinity before the
polynomial accuracy changes. The exceptional positions do not depend
on the test. -/
def RayWickRead (m : ℕ → ℕ) [∀ n,NeZero (m n)]
    {κ : ℕ → Type} [∀ j,Fintype (κ j)] (Q : ∀ j,κ j → SlabMode) (d : PacketPoint → ℂ) : Prop :=
  let a := fun j => barePolarRead (slabSymbol (Q j)) true
  ∀ᵐ X ∂cellLaw,
    (∃ p : ∀ j,MemLp (fun k : SlabWave => a j (X,k)) 2 waveLaw,
      ∃ q : MemLp (fun k : SlabWave => d (X,k)) 2 waveLaw,
        Tendsto (fun j => (p j).toLp _) atTop (𝓝 (q.toLp _))) ∧
    ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
      ∃ v : ℕ → ℂ,
        (∀ j,Tendsto (fun n => normalWickPair (n:=n) (M:=m n)
          (fixedBoard (branchPolynomial T) X) (fixedBoard (Q j) X)) atTop (𝓝 (v j))) ∧
        Tendsto v atTop (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*d (X,k) ∂waveLaw))

theorem ray_short_wick {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    {κ : ℕ → Type} [∀ j,Fintype (κ j)] (Q : ∀ j,κ j → SlabMode)
    (s : ∀ j x i k,slabSymbol (Q j) (reverseWave x) k i=slabSymbol (Q j) x i k)
    {d : PacketPoint → ℂ} (h : RayEntryLimit (fun j => barePolarRead (slabSymbol (Q j)) true) d) :
    RayWickRead m Q d := by
  obtain ⟨C,p,b⟩ := h.bound
  let a := fun j => barePolarRead (slabSymbol (Q j)) true
  unfold RayWickRead
  dsimp only
  filter_upwards [ray_cell_interior,Measure.ae_ae_of_ae_prod h.limit] with X hx l
  have c (j) : Continuous (fun k : SlabWave => a j (X,k)) :=
    (h.cont j).comp (continuous_const.prodMk continuous_id)
  have u (j) (k : SlabWave) := b j (X,k) ⟨hx.1.le,hx.2.le⟩
  obtain ⟨v,w,_,t⟩ := wave_slice p c u l
  refine ⟨⟨v,w,t⟩,?_⟩
  intro ι fi T
  let g := fun k : SlabWave => scalarPolynomial T (X,k)
  have cg : Continuous g := (scalar_polynomial_cont T).comp (continuous_const.prodMk continuous_id)
  refine ⟨fun j => ∫ k,g k*a j (X,k) ∂waveLaw,
    fun j => fixed_wick_limit hm T (Q j) X (fun _ _ _ => rfl) (s j),?_⟩
  apply tendsto_integral_of_dominated_convergence (fun k => ‖g k‖*C)
    (fun j => (cg.mul (c j)).aestronglyMeasurable)
    ((bare_wave_integrable cg).norm.mul_const C)
  · intro j
    filter_upwards with k
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (u j k) (norm_nonneg _)
  · filter_upwards [l] with k hk
    exact hk.const_mul _

end
end SlabHeat3D
