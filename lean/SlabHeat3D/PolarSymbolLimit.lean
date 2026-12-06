import SlabHeat3D.PolarSolutionModes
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

def polarDriftAction {α : Type} [Fintype α] (C R : Matrix α α ℂ) := Cᵀ*R+R*C

def polarSymbolAction (D R : Sym) (x : PacketPoint) :=
  (D (reverseWave x))ᵀ*R x+R x*D x

private theorem entry {a : ℕ → Fn} {f : Fn}
    (h : RayShortLimit 0 (fun j _ => a j) (fun _ => f)) : RayEntryLimit a f := by
  obtain ⟨K,p,w⟩ := h.bound
  exact ⟨fun j => (h.cont j).comp (continuous_const (y:=(0:ℝ)) |>.prodMk continuous_id),
    ⟨K,p,fun j => w j 0 ⟨le_rfl,le_rfl⟩⟩,
    h.limit.mono fun _ z => z 0 ⟨le_rfl,le_rfl⟩⟩

private theorem action_limit {D R : ℕ → Sym} {C T : Sym}
    (d : RayMatrixLimit 0 (fun j _ => D j) (fun _ => C))
    (a : RayMatrixLimit 0 (fun j _ => R j) (fun _ => T)) :
    Tendsto (fun j => Real.sqrt (matrixSymbolEnergy (fun x i k =>
      polarSymbolAction (D j) (R j) x i k-polarSymbolAction C T x i k))) atTop (𝓝 0) := by
  have v : RayMatrixLimit 0 (fun j _ x => (D j (reverseWave x))ᵀ)
      (fun _ x => (C (reverseWave x))ᵀ) :=
    fun i k => ray_short_reverse (d k i)
  have l := ray_short_matrix_mul v a
  have u := ray_short_matrix_mul a d
  have h : RayMatrixLimit 0 (fun j _ => polarSymbolAction (D j) (R j))
      (fun _ => polarSymbolAction C T) :=
    fun i k => ray_short_add (l i k) (u i k)
  have q := (ray_matrix_energy (a:=fun j => polarSymbolAction (D j) (R j))
    (f:=polarSymbolAction C T) (fun i k => entry (h i k))).2.sqrt
  rwa [Real.sqrt_zero] at q

/-- The transpose of a translation reverses k. On the actual bare
drift this is exactly C* in the frozen equation. -/
theorem polar_symbol_limit {R : Sym} (c : Continuous R)
    {D : ℕ → SpatialPolynomial} {r : ℕ → ℝ} (t : Tendsto r atTop (𝓝 0))
    (b : ∀ j x i k,‖barePolarDrift ν x i k-slabSymbol (D j).terms x i k‖≤r j) :
    Tendsto (fun j => Real.sqrt (matrixSymbolEnergy (fun x i k =>
      polarSymbolAction (fun y => slabSymbol (D j).terms y)
        (fun y => slabSymbol (polarSolutionModes R j) y) x i k-
      polarSymbolAction (barePolarDrift ν) R x i k))) atTop (𝓝 0) := by
  exact action_limit (D:=fun j x => slabSymbol (D j).terms x)
    (R:=fun j x => slabSymbol (polarSolutionModes R j) x)
    (C:=barePolarDrift ν) (T:=R) (polar_spatial_limit t b) (polar_solution_modes c)

end
end SlabHeat3D
