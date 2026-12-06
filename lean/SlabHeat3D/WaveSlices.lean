import SlabHeat3D.RaySections
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => Lp (Lp ℂ 2 waveLaw) 2 cellLaw

def waveSlices (f : H) : D := (ray_section_mem (Lp.memLp f)).toLp _

theorem wave_slices_ae (f : H) :
    ∀ᵐ X ∂cellLaw,⇑(waveSlices f X) =ᵐ[waveLaw] fun k => f (X,k) := by
  filter_upwards [(ray_section_mem (Lp.memLp f)).coeFn_toLp,ray_section_ae (Lp.memLp f)]
    with X e h
  unfold waveSlices
  rw [e]
  exact h

theorem wave_slices_norm (f : H) : ‖waveSlices f‖=‖f‖ := by
  have e : ‖waveSlices f‖^2=‖f‖^2 := by
    have v := bare_position_energy (Lp.memLp f)
    rw [Lp.toLp_coeFn] at v
    rw [v,←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wave_slices_ae f] with X h
    rw [real_inner_self_eq_norm_sq]
    exact ray_section_square _ h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- Fubini in the position and wave variables of R13. -/
def waveSliceIsometry : H →ₗᵢ[ℂ] D where
  toFun := waveSlices
  norm_map' := wave_slices_norm
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [wave_slices_ae (f+g),wave_slices_ae f,wave_slices_ae g,
      Lp.coeFn_add (waveSlices f) (waveSlices g),Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)]
      with X w u v e t
    rw [e,Pi.add_apply]
    apply Lp.ext
    filter_upwards [w,u,v,t,Lp.coeFn_add (waveSlices f X) (waveSlices g X)] with k a b c d l
    rw [a,d,l,Pi.add_apply,Pi.add_apply,b,c]
  map_smul' := by
    intro r f
    apply Lp.ext
    filter_upwards [wave_slices_ae (r • f),wave_slices_ae f,
      Lp.coeFn_smul r (waveSlices f),Measure.ae_ae_of_ae_prod (Lp.coeFn_smul r f)]
      with X w u e t
    simp only [RingHom.id_apply,e,Pi.smul_apply]
    apply Lp.ext
    filter_upwards [w,u,t,Lp.coeFn_smul r (waveSlices f X)] with k a b d l
    rw [a,d,l,Pi.smul_apply,Pi.smul_apply,b]

theorem wave_slices_onto : Function.Surjective waveSliceIsometry := by
  change ∀ y : D,y ∈ Set.range waveSliceIsometry
  apply Lp.induction (by norm_num) (fun y => y ∈ Set.range waveSliceIsometry)
  · intro c s hs hs'
    let f := (Prod.fst ⁻¹' s : Set PacketPoint).indicator (fun x => c x.2)
    have m : MemLp f 2 μ := ((Lp.memLp c).comp_snd cellLaw).indicator (measurable_fst hs)
    refine ⟨m.toLp _,?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    change waveSlices _=_
    apply Lp.ext
    filter_upwards [wave_slices_ae (m.toLp _),Measure.ae_ae_of_ae_prod m.coeFn_toLp,
      (indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hs'.ne) (c:=c))] with X u v w
    rw [w]
    apply Lp.ext
    refine (u.trans v).trans ?_
    by_cases h : X ∈ s
    · simp [f,h]
    · simpa [f,h] using (Lp.coeFn_zero ℂ 2 waveLaw).symm
  · rintro _ _ _ _ _ ⟨f,h⟩ ⟨g,k⟩
    exact ⟨f+g,by rw [map_add,h,k]⟩
  · exact waveSliceIsometry.isometry.isClosedEmbedding.isClosed_range

def waveSliceEquiv : H ≃ₗᵢ[ℂ] D :=
  LinearIsometryEquiv.ofSurjective waveSliceIsometry wave_slices_onto

end
end SlabHeat3D
