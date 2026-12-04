import SlabHeat3D.SlitTrace
import SlabHeat3D.PhysicalBandLimits
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

def bandAngle (d y : ℝ) := Real.arccos ((d+2-y^2)/2)

theorem interior_band_angle {d y : ℝ} (lo : d<y^2) (hi : y^2<d+4) :
    0<Real.sin (bandAngle d y) ∧ y^2=d+2-2*Real.cos (bandAngle d y) := by
  have l : -1<(d+2-y^2)/2 := by linarith
  have r : (d+2-y^2)/2<1 := by linarith
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr r) (Real.arccos_lt_pi.mpr l),
    by rw [bandAngle,Real.cos_arccos l.le r.le]; ring⟩

private theorem bank_orientation {x y : ℝ} (hx : x≠0) (hy : y≠0) :
    ∀ᶠ w in 𝓝[openBank x] (verticalPoint 0 y),
      w.re≠0 ∧ (0<x*y → 0≤w.re*w.im) ∧ (¬0<x*y → w.re*w.im≤0) := by
  have c : Continuous (fun w : ℂ => y*w.im) := continuous_const.mul Complex.continuous_im
  have p : 0<y*(verticalPoint 0 y).im := mul_self_pos.mpr hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (c.continuousAt.eventually
    (lt_mem_nhds p))] with w hw h
  have q : 0<x*w.re := by
    rcases lt_or_gt_of_ne hx with a|a
    · exact mul_pos_of_neg_of_neg a (by simpa [max_eq_left a.le] using hw.1.2)
    exact mul_pos a (by simpa [min_eq_left a.le] using hw.1.1)
  have r : 0<x*y*(w.re*w.im) := by
    rw [show x*y*(w.re*w.im)=x*w.re*(y*w.im) by ring]
    exact mul_pos q h
  exact ⟨openBank_ne hw,fun a => (pos_of_mul_pos_right r a.le).le,
    fun a => le_of_not_gt (fun b => a (pos_of_mul_pos_left r b.le))⟩

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

/-- x labels the side of approach. At the double roots the undivided
finite mirror kernel vanishes. Outside the closed bands both traces agree. -/
def finiteModeBank (k : Face M) (i j : Fin (n+1)) (J : ℕ) (x y : ℝ) : ℂ :=
  let d := slabBulkMass hν hε hs n M k
  let z := verticalPoint 0 y
  if y^2<d ∨ d+4<y^2 then finiteModeValue hν hε hs k i j J z
  else if y^2=d ∨ y^2=d+4 then 0
  else finiteMirrorGreen hν hε hs n M k z
    (if 0<x*y then lowerRoot (bandAngle d y) else upperRoot (bandAngle d y)) i j J

theorem physical_mode_bank_trace {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (i j : Fin (n+1)) (J : ℕ) (x y : ℝ),x≠0 →
    (verticalPoint 0 y∈offBulkBands (slabBulkMass hν hε hs n M k) →
      DifferentiableAt ℂ (finiteModeValue hν hε hs k i j J) (verticalPoint 0 y)) →
    Tendsto (finiteModeValue hν hε hs k i j J) (𝓝[openBank x] (verticalPoint 0 y))
      (𝓝 (finiteModeBank hν hε hs k i j J x y)) := by
  obtain ⟨E,ep,sm,b⟩ := physical_finite_band_limits hν
  refine ⟨E,ep,sm,?_⟩
  intro n M inst ε hε he hs k i j J x y hx hol
  let d := slabBulkMass hν hε hs n M k
  have dp : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  obtain ⟨rim,edge⟩ := b n M ε hε he hs k i j J y
  unfold finiteModeBank
  dsimp only
  split
  · next off => exact (hol (Or.inr off)).continuousAt.continuousWithinAt
  next inside =>
    change ¬(y^2<d ∨ d+4<y^2) at inside
    push Not at inside
    have sub : openBank x ⊆ offBulkBands d := fun _ h => Or.inl (openBank_ne h)
    split
    · next e =>
        change y^2=d ∨ y^2=d+4 at e
        rcases e with e|e
        · have q : (y:ℂ)^2=(d:ℂ) := by exact_mod_cast e
          exact (edge 1 (by norm_num) (by rw [q]; ring)).mono_left (nhdsWithin_mono _ sub)
        · have q : (y:ℂ)^2=(d:ℂ)+4 := by exact_mod_cast e
          exact (edge (-1) (by norm_num) (by rw [q]; ring)).mono_left (nhdsWithin_mono _ sub)
    next ne =>
      change ¬(y^2=d ∨ y^2=d+4) at ne
      obtain ⟨sp,disp⟩ := interior_band_angle (d:=d) (y:=y) (by grind) (by grind)
      obtain ⟨r,l⟩ := rim _ sp disp
      have hy : y≠0 := by rintro rfl; norm_num at inside; linarith
      have orient := bank_orientation hx hy
      split
      · next h =>
          apply r.mono_left
          exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
            (orient.mono (fun _ q => ⟨q.1,q.2.1 h⟩)))
      next h =>
        apply l.mono_left
        exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (orient.mono (fun _ q => ⟨q.1,q.2.2 h⟩)))

end
end SlabHeat3D
