import SlabHeat3D.RayShortIntegral
import SlabHeat3D.RayShortEnergy
import SlabHeat3D.RayShortWick
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
local notation "μ" => cellLaw.prod waveLaw

/-- R13 (115), frozen matrix and the diagonal used in R9 (77).
Both errors use the actual ray. No input order remains in this statement. -/
def RayFrozenRead (m : ℕ → ℕ) [∀ n,NeZero (m n)] (ν L : ℝ) (f : Sym)
    {κ : ℕ → Type} [∀ j,Fintype (κ j)] (Q : ∀ j,κ j → SlabMode) : Prop :=
  let D := bareIntegralSymbol ν L f
  let d := fun x => ∫ t in Ioc 0 L,bareDiagonal ν f t x
  let A := fun j => slabSymbol (Q j)
  let E := fun j x i k => A j x i k-D x i k
  (∀ i k,RayEntryLimit (fun j x => A j x i k) (fun x => D x i k)) ∧
    (∀ j,Integrable (matrixEnergyDensity (E j)) frameLaw) ∧
    Tendsto (fun j => matrixSymbolEnergy (E j)) atTop (𝓝 0) ∧
    (∀ᵐ x ∂μ,
      (∀ i k,IntegrableOn (fun t => bareOutputSymbol ν f t x i k) (Ioc 0 L)) ∧
      IntegrableOn (fun t => bareDiagonal ν f t x) (Ioc 0 L) ∧
      barePolarRead D true x=d x) ∧
    Tendsto (fun j => ∫ q,‖barePolarRead (A j) true (framePoint q)-d (framePoint q)‖^2 ∂frameLaw)
      atTop (𝓝 0) ∧
    RayWickRead m Q d

theorem ray_frozen_read {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    {ν L : ℝ} (hν : 0<ν) {a : ℕ → Sym} {f : Sym}
    (h : RayMatrixLimit L (fun n _ => a n) (fun _ => f))
    {κ : ℕ → Type} [∀ j,Fintype (κ j)] (Q : ∀ j,κ j → SlabMode)
    (s : ∀ j x i k,slabSymbol (Q j) (reverseWave x) k i=slabSymbol (Q j) x i k)
    {u : ℕ → ℕ} (v : Tendsto u atTop atTop)
    (e : ∀ j,∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i k,
      ‖bareIntegralSymbol ν L (a (u j)) x i k-slabSymbol (Q j) x i k‖<1/((j:ℝ)+1)) :
    RayFrozenRead m ν L f Q := by
  have b := ray_short_output hν h
  have c (n i k) : Continuous (fun x => a n x i k) :=
    ((h i k).cont n).comp ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)
  have g (i k) : RayEntryLimit (fun j x => slabSymbol (Q j) x i k)
      (fun x => bareIntegralSymbol ν L f x i k) := by
    apply ray_entry_transfer (ray_short_time (b i k)) v
      (fun j => slab_symbol_continuous _ i k) zero_le_one
    intro j x hx
    rw [one_mul]
    exact (e j x hx i k).le
  have d : RayEntryLimit (fun j => barePolarRead (slabSymbol (Q j)) true)
      (fun x => ∫ t in Ioc 0 L,bareDiagonal ν f t x) := by
    apply ray_entry_transfer (ray_short_time (ray_short_polar b)) v
      (fun j => bare_polar_cont (slab_symbol_continuous _) true) (K:=4) (by norm_num)
    intro j x hx
    change ‖(∫ t in Ioc 0 L,bareDiagonal ν (a (u j)) t x)-_‖≤_
    rw [←bare_diagonal_time hν L (c _) x]
    exact bare_polar_error (fun i k => (e j x hx i k).le)
  have w := ray_matrix_energy (a:=fun j => slabSymbol (Q j)) (f:=bareIntegralSymbol ν L f) g
  exact ⟨g,w.1,w.2,ray_diagonal_time hν h,(ray_entry_energy d).2,ray_short_wick hm Q s d⟩

end
end SlabHeat3D
