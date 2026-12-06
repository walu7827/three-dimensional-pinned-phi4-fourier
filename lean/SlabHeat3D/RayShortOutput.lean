import SlabHeat3D.RayShortProducts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

def RayMatrixLimit (L : ℝ) (a : ℕ → ℝ → Sym) (p : ℝ → Sym) :=
  ∀ i j,RayShortLimit L (fun n t x => a n t x i j) (fun t x => p t x i j)

theorem ray_short_matrix_mul {L : ℝ} {a b : ℕ → ℝ → Sym} {p r : ℝ → Sym}
    (h : RayMatrixLimit L a p) (v : RayMatrixLimit L b r) :
    RayMatrixLimit L (fun n t x => a n t x*b n t x) (fun t x => p t x*r t x) := by
  intro i j
  simp only [Matrix.mul_apply,Fintype.sum_bool]
  exact ray_short_add (ray_short_mul (h i true) (v true j)) (ray_short_mul (h i false) (v false j))

theorem ray_short_selected {L : ℝ} {a b c : ℕ → ℝ → Sym} {p r y : ℝ → Sym}
    (h : RayMatrixLimit L a p) (v : RayMatrixLimit L b r) (u : RayMatrixLimit L c y) :
    RayMatrixLimit L (fun n t => shiftProducts (fun x => a n t x false)
      (fun x => b n t x false) (fun x => c n t x true))
      (fun t => shiftProducts (fun x => p t x false) (fun x => r t x false)
        (fun x => y t x true)) := by
  exact ray_short_products
    (p:=fun t x => p t x false) (r:=fun t x => r t x false) (y:=fun t x => y t x true)
    (P:=fun n t x => a n t x false) (R:=fun n t x => b n t x false)
    (Y:=fun n t x => c n t x true) (h false) (v false) (u true)

/-- All three contractions with the original, possibly discontinuous, input. -/
theorem ray_short_output {ν L : ℝ} (hν : 0<ν) {a : ℕ → Sym} {f : Sym}
    (h : RayMatrixLimit L (fun n _ => a n) (fun _ => f)) :
    RayMatrixLimit L (fun n => bareOutputSymbol ν (a n)) (bareOutputSymbol ν f) := by
  have d : RayMatrixLimit L (fun _ _ x => bareSymbol ν x) (fun _ x => bareSymbol ν x) :=
    fun i j => ray_short_fixed L ((bare_chart_approx ν L) i j).exactCont
  have c : RayMatrixLimit L (fun _ t x => lineSymbol ν t x) (fun t x => lineSymbol ν t x) :=
    fun i j => ray_short_fixed L ((bare_line_approx hν L) i j).exactCont
  have z : RayMatrixLimit L (fun _ _ x => lineSymbol ν 0 x) (fun _ x => lineSymbol ν 0 x) :=
    fun i j => ray_short_fixed L ((bare_zero_approx hν L) i j).exactCont
  have p := ray_short_matrix_mul c d
  exact ray_short_selected p (ray_short_matrix_mul z d)
    (ray_short_matrix_mul h (ray_short_matrix_mul d p))

theorem ray_short_polar {L : ℝ} {a : ℕ → ℝ → Sym} {p : ℝ → Sym}
    (h : RayMatrixLimit L a p) :
    RayShortLimit L (fun n t => barePolarRead (a n t) true) (fun t => barePolarRead (p t) true) := by
  have k (z : ℂ) := ray_short_fixed L (f:=fun _ _ => z) continuous_const
  have u (i j) := ray_short_mul (ray_short_mul (k (conj (energyPolar true i))) (h i j))
    (k (energyPolar true j))
  change RayShortLimit L (fun n t x => barePolarRead (a n t) true x) (fun t x => barePolarRead (p t) true x)
  simp only [barePolarRead,Fintype.sum_bool]
  exact ray_short_add (ray_short_add (u true true) (u true false))
    (ray_short_add (u false true) (u false false))

end
end SlabHeat3D
