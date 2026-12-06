import SlabHeat3D.IntegratedImages
import SlabHeat3D.PhysicalWaveRegion
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

abbrev WaveIndex (J : ℕ) := Bool × Fin J × Bool × Bool

def waveSign (b : Bool) : ℝ := if b then 1 else -1

variable {n M J : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def physicalWave (i j : Site n M) (t : ℝ) (b : WaveIndex J) : AngularField :=
  fun θ => planeWave (cutMassContrast hν hε hs n M) (physicalMassSq hν hε hs n M)
    (waveSign b.1) t j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2 θ

def physicalField (i j : Site n M) (J : ℕ) (t : ℝ) : AngularField :=
  fun θ x y => ∑ b : WaveIndex J,physicalWave hν hε hs i j t b θ x y

theorem physical_grid_reading (i j : Site n M) (J : ℕ) (t : ℝ) :
    angularSiteMain hν hε hs i j J t=gridReading (i.2-j.2) (physicalField hν hε hs i j J t) := by
  simp only [angularSiteMain,gridReading,sampled_plane_wave,physicalField,physicalWave,WaveIndex,
    Fintype.sum_prod_type,←Fin.sum_univ_eq_sum_range,Fintype.sum_bool,waveSign,if_true,Bool.false_eq_true,if_false]

def waveMass (J : ℕ) (L r : ℝ) :=
  ∑ b : WaveIndex J,pathBound L r b.2.1.val

theorem wave_mass_nonneg (J : ℕ) {L r : ℝ} (lp : 0<L) (rp : 0<r) : 0≤waveMass J L r :=
  sum_nonneg (fun _ _ => by unfold pathBound; positivity)

/-- The same finite extension is used for grid sampling and for the
continuous images. No interpolation of the Hartree potential is needed. -/
theorem physical_box_fields {ν : ℝ} (hν : 0<ν) :
    ∃ E r L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<r ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (J : ℕ) (t : ℝ),0≤t →
      ∀ b : WaveIndex J,BoxData r (pathBound L r b.2.1.val*Real.exp ((1+1/r)*t))
        (physicalWave hν hε hs i j t b) := by
  obtain ⟨E,r,L,ep,sm,rp,lp,spec⟩ := physical_wave_region hν
  refine ⟨E,r,L,ep,sm,rp,lp,?_⟩
  intro n M inst ε hε he hs i j J t ht b
  let V := cutMassContrast hν hε hs n M
  let m := physicalMassSq hν hε hs n M
  let s := waveSign b.1
  have sg : ‖s‖=1 := by unfold s waveSign; split <;> simp
  have reg := spec n M ε hε he hs s sg
  have re (x : ℝ) : |(x:ℂ).im|≤r := by simpa using rp.le
  have per := plane_wave_periods V m s t j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2
  constructor
  · rw [continuous_iff_continuousAt]
    intro z
    exact continuousAt_plane_wave
      (θ:=fun w : ℝ × ℝ × ℝ => w.1) (x:=fun w => w.2.1) (y:=fun w => w.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) V m s t j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2
      (reg z.1 _ _ (re z.2.1) (re z.2.2)).1
  · intro θ y
    refine ⟨fun x => (per θ x y).1,?_,?_⟩
    · intro x hx
      exact differentiableAt_plane_wave (x:=id) (y:=fun _ => (y:ℂ)) differentiableAt_id
        (differentiableAt_const _) V m s t j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2 θ (reg θ x _ hx (re y)).1
    · intro x hx
      exact (reg θ x _ hx (re y)).2 t ht j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2
  · intro θ x
    refine ⟨fun y => (per θ x y).2,?_,?_⟩
    · intro y hy
      exact differentiableAt_plane_wave (x:=fun _ => (x:ℂ)) (y:=id) (differentiableAt_const _)
        differentiableAt_id V m s t j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2 θ (reg θ _ y (re x) hy).1
    · intro y hy
      exact (reg θ _ y (re x) hy).2 t ht j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2

end
end SlabHeat3D
