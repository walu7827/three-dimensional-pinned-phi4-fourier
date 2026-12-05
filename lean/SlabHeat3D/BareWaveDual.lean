import SlabHeat3D.BareRayCollision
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
open private approximate_row from SlabHeat3D.BareClosedRows
local notation "H" => Lp ℂ 2 waveLaw

/-- Freeze X before approximating. Every finite translation is a
scalar polynomial test, with the same coefficients and wave shifts. -/
theorem bare_wave_dual (X : ℝ) (y : H) {C : ℝ} (cp : 0≤C)
    (b : ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode)
      (u : MemLp (fun k => scalarPolynomial T (X,k)) 2 waveLaw),
      ‖⟪y,u.toLp _⟫_ℂ‖≤C*‖u.toLp _‖) : ‖y‖≤C := by
  haveI : waveLaw.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure waveLaw
  have d : DenseRange (ContinuousMap.toLp 2 waveLaw ℂ (E:=ℂ)) :=
    ContinuousMap.toLp_denseRange ℂ waveLaw ℂ (by norm_num)
  have e (z : H) : ‖⟪y,z⟫_ℂ‖≤C*‖z‖ := by
    refine d.induction_on (p:=fun z => ‖⟪y,z⟫_ℂ‖≤C*‖z‖) z
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro g
    obtain ⟨K,q,a,c,r,t,w⟩ := approximate_row (f:=fun x => g x.2) X g.continuous
    obtain ⟨u,v,_,l⟩ := wave_slice q
      (fun j => (c j).comp (continuous_const.prodMk continuous_id)) r t
    have h : v.toLp _=ContinuousMap.toLp 2 waveLaw ℂ g :=
      Lp.ext (v.coeFn_toLp.trans (ContinuousMap.coeFn_toLp waveLaw g).symm)
    rw [←h]
    apply le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=y)).inner l |>.norm)
      (l.norm.const_mul C)
    intro j
    obtain ⟨ι,fi,T,m⟩ := w j
    let P := fun i => (⟨(T i).limit,(T i).freq,(T i).step.1,(T i).step.2.1,(T i).step.2.2⟩ : ScalarMode)
    have aeq : (fun k : SlabWave => a j (X,k))=fun k => scalarPolynomial P (X,k) :=
      funext fun k => m (X,k)
    have aux (f : SlabWave → ℂ) (a : f=fun k => scalarPolynomial P (X,k))
        (u : MemLp f 2 waveLaw) : ‖⟪y,u.toLp _⟫_ℂ‖≤C*‖u.toLp _‖ := by
      subst f
      exact b P u
    exact aux _ aeq (u j)
  by_cases h : y=0
  · simpa [h] using cp
  have a := e y
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,pow_two] at a
  exact le_of_mul_le_mul_right a (norm_pos_iff.mpr h)

theorem bare_diagonal_mem (p : 0<ν) {F : Bool → Bool → Fn} {f : Fn}
    (h : RayMatrixLimit L (fun n _ x => slabSymbol (fejerPolynomial F n) x)
      (fun _ => branchMatrix f)) :
    ∀ᵐ X ∂cellLaw,MemLp (bareTimeDiagonal ν L f X) 2 waveLaw := by
  have a := ray_short_time (ray_short_polar (ray_short_output p h))
  obtain ⟨K,_,b⟩ := a.bound
  filter_upwards [ray_cell_interior,Measure.ae_ae_of_ae_prod a.limit] with X hx v
  have c n := (a.cont n).comp (continuous_const (y:=X) |>.prodMk (continuous_id (X:=SlabWave)))
  exact MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (c n).aestronglyMeasurable) v) K
      (v.mono fun k e => le_of_tendsto' e.norm (fun n => b n (X,k) ⟨hx.1.le,hx.2.le⟩))

end
end SlabHeat3D
