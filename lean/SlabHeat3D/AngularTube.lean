import SlabHeat3D.AngularSymbol
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Topology

private abbrev Base := ℝ × ℝ × ThreeAngles
private abbrev Shift := ℝ × ThreeAngles

/-- A single slack parameter controls the mass, both root moduli,
the free denominator and the bath coefficient. -/
private def good (Q : ℝ) (x : Base × Shift) : Prop :=
  let r := x.2.1
  let w := shiftedEnergy x.1.1 x.1.2.2 x.2.2
  let q := shiftedRoot x.1.2.2 x.2.2
  let b := signedBath x.1.2.1 w
  w∈slitPlane ∧ r<‖w‖ ∧ q≠0 ∧ ‖q‖<Q ∧ ‖q⁻¹‖<Q ∧ r*‖b‖<1 ∧ r<‖1-b*q‖

private theorem good_near_real {Q : ℝ} (hq : 1<Q) (x : Base) (mp : 0<x.1)
    (hs : ‖x.2.1‖=1) (hu : x.2.2∈unitAngles) :
    (x,(0:Shift))∈interior {y | good Q y} := by
  let p := (x,(0:Shift))
  let w := fun y : Base × Shift => shiftedEnergy y.1.1 y.1.2.2 y.2.2
  let q := fun y : Base × Shift => shiftedRoot y.1.2.2 y.2.2
  let b := fun y : Base × Shift => signedBath y.1.2.1 (w y)
  let r := fun y : Base × Shift => y.2.1
  obtain ⟨t,tp,wt⟩ := shifted_energy_real mp hu
  have eq : w p=(t:ℂ) := wt
  have sp : w p∈slitPlane := eq.symm ▸ ofReal_mem_slitPlane.mpr tp
  have wn : 0<‖w p‖ := by rw [eq,norm_real,Real.norm_eq_abs,abs_of_pos tp]; exact tp
  have qu : ‖q p‖=1 := by
    have e : x.2.2.1∈sphere (0:ℂ) 1 := hu.1
    simpa [q,p,shiftedRoot,Metric.mem_sphere] using e
  have qn := norm_pos_iff.mp (zero_lt_one.trans_eq qu.symm)
  have bn : 0<‖1-b p*q p‖ := by
    apply norm_pos_iff.mpr
    change 1-signedBath x.2.1 (w p)*q p≠0
    rw [eq]; exact real_face_nonzero hs tp qu
  have wc : ContinuousAt w p := by unfold w shiftedEnergy shiftedPair; fun_prop
  have qc : ContinuousAt q p := by unfold q shiftedRoot; fun_prop
  have rc : ContinuousAt r p := by unfold r; fun_prop
  have cp : ContinuousAt (fun z : ℂ => z^((1:ℂ)/2)) (w p) :=
    (differentiableAt_id.cpow_const sp).continuousAt
  have bc : ContinuousAt b p :=
    continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_snd.comp continuousAt_fst).fst) |>.mul (cp.comp wc)).mul continuousAt_const)
  apply mem_interior_iff_mem_nhds.mpr
  have sw : ∀ᶠ y in 𝓝 p,w y∈slitPlane := wc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds sp)
  exact sw.and
    ((rc.eventually_lt wc.norm wn).and ((qc.eventually_ne qn).and
      ((qc.norm.eventually_lt continuousAt_const (qu.trans_lt hq)).and
        (((qc.inv₀ qn).norm.eventually_lt continuousAt_const (by rwa [norm_inv,qu,inv_one])).and
          (((rc.mul bc.norm).eventually_lt continuousAt_const (by change (0:ℝ)*_ < 1; simp)).and
            (rc.eventually_lt (continuousAt_const.sub (bc.mul qc)).norm bn))))))

theorem uniform_angular_tube {A D Q : ℝ} (ap : 0<A) (hq : 1<Q) :
    ∃ r : ℝ,0<r ∧ ∀ m∈Icc A D,∀ s : ℝ,‖s‖=1 → ∀ u∈unitAngles,∀ h : ThreeAngles,‖h‖≤r →
      let w := shiftedEnergy m u h
      let q := shiftedRoot u h
      let b := signedBath s w
      w∈slitPlane ∧ r≤‖w‖ ∧ q≠0 ∧ ‖q‖≤Q ∧ ‖q⁻¹‖≤Q ∧ ‖b‖≤1/r ∧ r≤‖1-b*q‖ := by
  let S : Set Base := Icc A D ×ˢ sphere 0 1 ×ˢ unitAngles
  have sc : IsCompact S := isCompact_Icc.prod ((isCompact_sphere ..).prod
    ((isCompact_sphere ..).prod ((isCompact_sphere ..).prod (isCompact_sphere ..))))
  have sub : S ×ˢ ({0} : Set Shift) ⊆ interior {y | good Q y} := by
    rintro ⟨x,y⟩ ⟨⟨m,s,u⟩,rfl⟩
    exact good_near_real hq x (ap.trans_le m.1) (by simpa [Metric.mem_sphere] using s) u
  obtain ⟨U,W,_,wo,su,zw,inc⟩ := generalized_tube_lemma sc isCompact_singleton isOpen_interior sub
  obtain ⟨r,rp,rw'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (wo.mem_nhds (zw (mem_singleton 0)))
  refine ⟨r,rp,?_⟩
  intro m hm s hs u hu h hh
  have a : (m,s,u)∈U := su ⟨hm,by simpa [Metric.mem_sphere] using hs,hu⟩
  have c : (r,h)∈W := rw' (mem_closedBall_zero_iff.mpr
    (norm_prod_le_iff.mpr ⟨by rw [Real.norm_eq_abs,abs_of_pos rp],hh⟩))
  have t : ((m,s,u),r,h)∈interior {y | good Q y} := inc ⟨a,c⟩
  obtain ⟨sp,w,nz,hi,lo,k,g⟩ := show good Q ((m,s,u),r,h) from (interior_subset (s:={y | good Q y}) t)
  exact ⟨sp,w.le,nz,hi.le,lo.le,(le_div_iff₀ rp).mpr (by rw [mul_comm]; exact k.le),g.le⟩

end
end SlabHeat3D
