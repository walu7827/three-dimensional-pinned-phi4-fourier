import SlabHeat3D.FreeCoordinates
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

theorem angular_chart {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    let o : LocalPoint := (((m,v),0),0)
    let q : AngularPoint := ((m,v),z)
    ∃ inv : ChartPoint → ChartPoint,
      ContDiffAt ℝ ⊤ (toAngles z inv) o ∧ ContDiffAt ℝ ⊤ (fromAngles z) q ∧
      toAngles z inv o=q ∧ fromAngles z q=o ∧
      (∀ᶠ p in 𝓝 q, toAngles z inv (fromAngles z p)=p) ∧
      ∀ᶠ l in 𝓝 o, fromAngles z (toAngles z inv l)=l ∧
        (toAngles z inv l).1=l.1.1 ∧
        phase l.1.1.1 l.1.1.2 (toAngles z inv l).2=planar z l.1-l.2^2 := by
  intro o q
  let p := base m v z
  have hc := (small_rank_iff hm z).mp hr
  obtain ⟨reg,center⟩ := normal_at_center hm hs hc
  obtain ⟨inv,sm,fix,left,right⟩ := normal_inverse_split hc.1 reg
  have po : packPoint z o=(p,0) := Prod.ext (plane_at_zero z (m,v)) rfl
  have rq : rawPoint z q=(p,0) := raw_center hm hs hc
  have ps := pack_smooth z o
  have rs : ContDiffAt ℝ ⊤ (rawPoint z) q := raw_smooth hm hs hc
  have it : ContDiffAt ℝ ⊤ inv (packPoint z o) := by rw [po]; exact sm
  have bs : ContDiffAt ℝ ⊤ (shifted z.1) (inv (packPoint z o)) := by
    rw [po,fix]
    exact (((normal_smooth reg ⊤).comp (f := Prod.fst) (p,0) contDiffAt_fst).add
      contDiffAt_snd).prodMk contDiffAt_fst.snd.snd
  have ns : ContDiffAt ℝ ⊤ (normalMap z.1) (rawPoint z q) := by
    rw [rq]
    exact (normal_map_regular hc.1 reg).1
  have fs : ContDiffAt ℝ ⊤ (fun t : AngularPoint => freeInverse z t.2.2) q := by
    unfold freeInverse
    fun_prop
  have ts : ContDiffAt ℝ ⊤ (toAngles z inv) o :=
    contDiffAt_fst.fst.prodMk (bs.comp (g := shifted z.1) (f := inv ∘ packPoint z) o (it.comp o ps))
  have us : ContDiffAt ℝ ⊤ (fromAngles z) q :=
    (contDiffAt_fst.prodMk fs).prodMk (ns.comp q rs).snd
  have eq : toAngles z inv o=q := by
    rw [toAngles,po,fix]
    refine Prod.ext rfl ?_
    simpa only [shifted,add_zero,graph,p] using center
  have t : Tendsto (packPoint z) (𝓝 o) (𝓝 (p,0)) := by
    simpa only [po] using ps.continuousAt.tendsto
  have u : Tendsto (rawPoint z) (𝓝 q) (𝓝 (p,0)) := by
    simpa only [rq] using rs.continuousAt.tendsto
  have rt := t.eventually right
  have e := unpack_forward hc inv o rt.self_of_nhds.1
  rw [eq] at e
  refine ⟨inv,ts,us,eq,e,?_,?_⟩
  · exact (u.eventually left).mono fun x hx => unpack_backward hc inv x hx
  · filter_upwards [rt] with l hl
    exact ⟨unpack_forward hc inv l hl.1,rfl,hl.2.2 l.1.1.2 rfl⟩

theorem angular_wave_factor {z : RealTriple} {inv : ChartPoint → ChartPoint} {l : LocalPoint}
    (e : phase l.1.1.1 l.1.1.2 (toAngles z inv l).2=planar z l.1-l.2^2)
    (t : ℝ) (a : Direction → ℂ) :
    Complex.exp (((-t*phase l.1.1.1 l.1.1.2 (toAngles z inv l).2 : ℝ):ℂ)*I)*a l.1.2 =
      Complex.exp (((t*l.2^2 : ℝ):ℂ)*I)*planarWave z l.1.1 t a l.1.2 := by
  rw [e,planarWave,←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

end Dispersion

end
end SlabHeat3D
