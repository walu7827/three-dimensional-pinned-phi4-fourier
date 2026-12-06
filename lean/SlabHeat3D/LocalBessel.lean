import SlabHeat3D.FixedShiftLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

private def modeMap (h : RelativeStep) : C(SlabWave,ℂ) :=
  ⟨stepWave h,by unfold stepWave; fun_prop⟩

private def modeLp (h : RelativeStep) : H := (modeMap h).toLp 2 waveLaw ℂ

private theorem modes_orthonormal : Orthonormal ℂ modeLp := by
  apply orthonormal_iff_ite.mpr
  intro i j
  unfold modeLp
  rw [ContinuousMap.inner_toLp]
  exact (step_match j i).trans (by simp [eq_comm])

def waveComponent (v : H) (h : RelativeStep) := ⟪modeLp h,v⟫_ℂ

theorem component_square (v : H) (s : Finset RelativeStep) :
    √(∑ h ∈ s,‖waveComponent v h‖^2)≤‖v‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg _,modes_orthonormal.sum_inner_products_le v⟩

theorem component_local {X : ℝ} {f : PacketPoint → ℂ}
    (p : MemLp (fun k => f (X,k)) 2 waveLaw) (h : RelativeStep) :
    waveComponent (p.toLp _) h=localCoefficient f X h := by
  rw [waveComponent,L2.inner_def,localCoefficient]
  apply integral_congr_ae
  filter_upwards [p.coeFn_toLp,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) waveLaw (modeMap h)]
    with k a b
  unfold modeLp
  rw [a,b]
  rfl

theorem wave_norm_square {f : SlabWave → ℂ} (p : MemLp f 2 waveLaw) :
    ‖p.toLp f‖^2=∫ k,‖f k‖^2 ∂waveLaw := by
  have e {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
      ⟪v,v⟫_ℂ=(‖v‖:ℂ)^2 := inner_self_eq_norm_sq_to_K v
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,←e,L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [p.coeFn_toLp] with k a
  rw [a,e,Complex.ofReal_pow]

end
end SlabHeat3D
