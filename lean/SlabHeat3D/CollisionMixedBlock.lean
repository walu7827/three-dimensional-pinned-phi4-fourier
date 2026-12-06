import SlabHeat3D.CollisionSecondDerivative
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem second_four {a b c d : WaveOffsets → ℝ}
    (ha : ContDiff ℝ ⊤ a) (hb : ContDiff ℝ ⊤ b) (hc : ContDiff ℝ ⊤ c) (hd : ContDiff ℝ ⊤ d) :
    fderiv ℝ (fderiv ℝ (a+b-c-d)) 0=
      fderiv ℝ (fderiv ℝ a) 0+fderiv ℝ (fderiv ℝ b) 0-
      fderiv ℝ (fderiv ℝ c) 0-fderiv ℝ (fderiv ℝ d) 0 := by
  have t {f : WaveOffsets → ℝ} (h : ContDiff ℝ ⊤ f) := h.differentiable (by simp)
  have s {f : WaveOffsets → ℝ} (h : ContDiff ℝ ⊤ f) :
      Differentiable ℝ (fderiv ℝ f) :=
    (h.fderiv_right (m:=⊤) le_top).differentiable (by simp)
  have e : fderiv ℝ (a+b-c-d)=fderiv ℝ a+fderiv ℝ b-fderiv ℝ c-fderiv ℝ d := by
    funext x
    rw [fderiv_sub (((t ha x).add (t hb x)).sub (t hc x)) (t hd x),
      fderiv_sub ((t ha x).add (t hb x)) (t hc x),fderiv_add (t ha x) (t hb x)]
    rfl
  rw [e,fderiv_sub (((s ha 0).add (s hb 0)).sub (s hc 0)) (s hd 0),
    fderiv_sub ((s ha 0).add (s hb 0)) (s hc 0),fderiv_add (s ha 0) (s hb 0)]

/-- The three groups of coordinate directions are the three free waves. -/
def collisionDirection (i : Fin 3 × Fin 3) : WaveOffsets :=
  ![(waveDirection i.2,0,0),(0,waveDirection i.2,0),(0,0,waveDirection i.2)] i.1

def collisionHessian (ν : ℝ) (k : FreeWaves) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0
    (collisionDirection i) (collisionDirection j)

theorem collision_hessian_symm {ν : ℝ} (p : 0<ν) (k : FreeWaves) :
    (collisionHessian ν k).IsSymm := by
  have h := ((collision_chart_smooth p k).contDiffAt (x:=0)).isSymmSndFDerivAt le_top
  exact Matrix.IsSymm.ext (fun i j => h (collisionDirection j) (collisionDirection i))

/-- Only the dependent fourth frequency contributes to the (0,1) block.
Its minus sign comes from the energy phase, with both momentum signs positive. -/
theorem collision_mixed_block {ν : ℝ} (p : 0<ν) (k : FreeWaves) :
    (collisionHessian ν k).submatrix (fun i => (0,i)) (fun j => (1,j))=
      -dispersionHessian ν (collisionWaves k 3) := by
  have c (a) (A : WaveOffsets →L[ℝ] RealTriple) :
      ContDiff ℝ ⊤ (legChart ν a ∘ A) := (leg_chart_smooth p a).comp_continuousLinearMap
  ext i j
  change fderiv ℝ (fderiv ℝ (collisionChart ν k)) 0 (waveDirection i,0,0)
    (0,waveDirection j,0)= -fderiv ℝ (fderiv ℝ (legChart ν (k.1+k.2.1-k.2.2))) 0
      (waveDirection i) (waveDirection j)
  rw [collision_chart_eq,second_four (c _ _) (c _ _) (c _ _) (c _ _)]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,leg_chart_second p]
  simp [offsetD,offsetA,offsetB,offsetC]

end
end SlabHeat3D
