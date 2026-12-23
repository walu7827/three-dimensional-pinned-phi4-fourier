import SlabHeat3D.M4RetAccess
import SlabHeat3D.M4DirKernel

/-!
# M4: le:dir-strict and le:dir-access for the return kernel of the slab

directional.tex, eq:dir-J, le:dir-access and le:dir-strict, for the concrete kernel: the fibre
measure of the regular resonance ([fibreMeasure](SlabHeat3D/M4RetFibre.lean)) pushed to the three
new legs `(k_1,k_2,k_3)`, `k_3` the dependent wave of the closed quartet (in all three resonant
patterns the bare leg is the dependent wave). Then `𝒥(a)(k)=∫a(p_1)a(p_2)a(p_3)dμ_k`, `λ(k)=μ_k(K³)`,
and le:dir-access holds for every `ψ≥0` positive at the normal velocity of some wave.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate CompactlySupported
variable {ν : ℝ} (p : 0<ν)

/-- The three new legs over the outer wave `k_0`. -/
def legsMap (k0 : SlabWave) (x : Inner2) : SlabWave × SlabWave × SlabWave :=
  (x.1,x.2,lastWave (k0,x.1,x.2))

theorem legsMap_cont (k0 : SlabWave) : Continuous (legsMap k0) := by
  unfold legsMap; fun_prop

/-- The return kernel `μ_k` on the new legs. -/
def retKernel (k0 : SlabWave) : Measure (SlabWave × SlabWave × SlabWave) :=
  (fibreMeasure p k0).map (legsMap k0)

instance fibre_finite (k0 : SlabWave) : IsFiniteMeasure (fibreMeasure p k0) := by
  unfold fibreMeasure; infer_instance

instance retKernel_finite (k0 : SlabWave) : IsFiniteMeasure (retKernel p k0) := by
  unfold retKernel; infer_instance

/-- `λ(k)=μ_k(K³)` is the representation of the constant weight. -/
theorem retKernel_mass (k0 : SlabWave) :
    (retKernel p k0).real univ=Lrep p ⟨fun _ => 1,continuous_const⟩ k0 := by
  rw [← fibre_integral p k0 ⟨fun _ => 1,continuous_const⟩,retKernel,
    measureReal_def,Measure.map_apply (legsMap_cont k0).measurable MeasurableSet.univ]
  simp [measureReal_def]

theorem retKernel_mass_bound : ∃ lp : ℝ,∀ k0,(retKernel p k0).real univ ≤ lp := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Lrep_spec p ⟨fun _ => (1:ℝ),continuous_const⟩).1.continuousOn
  exact ⟨B,fun k0 => by rw [retKernel_mass]; exact (le_abs_self _).trans (hB k0 trivial)⟩

/-- **le:dir-access for the slab kernel.** -/
theorem retKernel_access {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) {b0 : SlabWave}
    (hb0 : 0<ψ (nvel ν b0)) :
    ∃ c>0,∀ k0,c ≤ retJl (retKernel p) (fun k => ψ (nvel ν k)+ψ (-nvel ν k)) k0 := by
  have cA : Continuous (accW ν ψ) := (cψ.comp (nvel_cont p)).add (cψ.comp (nvel_cont p).neg)
  have A0 : ∀ y,0 ≤ accW ν ψ y := fun y => add_nonneg (hψ0 _) (hψ0 _)
  let G : C(Inner2,ℝ) := ⟨fun x => accW ν ψ x.1+accW ν ψ x.2,(cA.comp continuous_fst).add (cA.comp continuous_snd)⟩
  have hrep := Lrep_spec p G
  have pos := access_pos p cψ hψ0 hb0 hrep
  obtain ⟨c,hc,hlow⟩ := access_compact hrep.1 pos
  refine ⟨c,hc,fun k0 => (hlow k0).trans ?_⟩
  rw [← fibre_integral p k0 G,retJl,retKernel]
  have m3 : Continuous fun q : SlabWave × SlabWave × SlabWave => accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2 :=
    ((cA.comp continuous_fst).add (cA.comp continuous_snd.fst)).add (cA.comp continuous_snd.snd)
  change _ ≤ ∫ q,accW ν ψ q.1+accW ν ψ q.2.1+accW ν ψ q.2.2 ∂(fibreMeasure p k0).map (legsMap k0)
  rw [integral_map (legsMap_cont k0).measurable.aemeasurable m3.aestronglyMeasurable]
  refine integral_mono ?_ ?_ fun x => ?_
  · exact G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (m3.comp (legsMap_cont k0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · simp only [G,ContinuousMap.coe_mk,legsMap,accW]
    have := A0 (lastWave (k0,x.1,x.2)); simp only [accW] at this
    linarith

/-- **le:dir-strict on the slab**: for `ψ≥0` continuous, vanishing below `v_*>0`, bounded, and
positive at the normal velocity of some wave, the weight of le:dir-strict exists for the return
kernel of the slab, with `λ(k)=μ_k(K³)`. -/
theorem dir_strict_slab {bm bp vs Ψ : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp) (hvs : 0<vs)
    {ψ : ℝ → ℝ} (cψ : Continuous ψ) (hψ0 : ∀ u,0 ≤ ψ u) (hψs : ∀ u ≤ vs,ψ u=0) (hψb : ∀ u,ψ u ≤ Ψ)
    {b0 : SlabWave} (hb0 : 0<ψ (nvel ν b0)) :
    ∃ T0>0,∃ ξ0>0,∃ T1 ∈ Set.Ioo 0 T0,∃ a : ℝ → ℝ → SlabWave → ℝ,(∀ x k,Continuous fun t => a t x k) ∧
      (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+ξ0 ≤ a 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,a T0 x k ≤ 1-ξ0) ∧
      ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => a s x k) dt t ∧
        HasDerivAt (fun y => a t y k) dx x ∧ ∀ b ∈ Icc bm bp,
          -dt+nvel ν k*dx+2*b*(retJ (retKernel p) (a t x) k-(retKernel p k).real univ*a t x k) ≤ -ξ0 := by
  obtain ⟨lp,hlp⟩ := retKernel_mass_bound p
  obtain ⟨c,hc,hlow⟩ := retKernel_access p cψ hψ0 hb0
  exact dir_strict_kernel (retKernel p) (nvel ν) (nvel_cont p).measurable hbm hbmp hvs hlp ψ cψ.measurable
    hψ0 hψs hψb (access_of_lower (retKernel p) (nvel ν) (nvel_cont p).measurable ψ cψ.measurable hψ0 hψb hc hlow)

end
end SlabHeat3D.EulerSum
