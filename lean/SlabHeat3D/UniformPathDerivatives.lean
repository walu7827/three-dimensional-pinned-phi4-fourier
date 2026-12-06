import SlabHeat3D.AnnularPaths
import SlabHeat3D.AngularTube
import SlabHeat3D.PhysicalPathSymbol
import Mathlib.Analysis.Complex.Liouville
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Metric Set

def pathBound (L r : ℝ) (p : ℕ) :=
  ((L*2)^2/(r/2)^2*((L/(r/2))^2)^p)/(2*r)

/-- All three angular directions can vary on the same complex disc.
The mass parameter may range over the whole physical compact interval. -/
theorem uniform_shifted_paths {ν : ℝ} (hν : 0<ν) :
    ∃ E r L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<r ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (m : ℝ),m∈Icc (ν^2) (2*ν^2) → ∀ s : ℝ,‖s‖=1 → ∀ u∈unitAngles,
      ∀ v : ThreeAngles,‖v‖≤1 → ∀ (i j : Fin (n+1)) (p : ℕ) (a c : Bool),
        let V := cutMassContrast hν hε hs n M
        let f := fun z => shiftedAmplitude V m s u i j p a c (angleLine v z)
        ∀ z : ℂ,‖z‖≤r → DifferentiableAt ℂ f z ∧ ‖f z‖≤pathBound L r p := by
  obtain ⟨Q,hq,ann⟩ := uniform_annular_paths hν
  obtain ⟨r,rp,tube⟩ := uniform_angular_tube (D:=2*ν^2) (sq_pos_of_pos hν) hq
  obtain ⟨E,L,ep,sm,lp,bound⟩ := ann (1/r) r (by positivity) rp
  refine ⟨E,r,L,ep,sm,rp,lp,?_⟩
  intro n M inst ε hε he hs m hm s sign u hu v hv i j p a c V f z hz
  obtain ⟨sp,wn,nz,hi,lo,bk,g⟩ := tube m hm s sign u hu (angleLine v z) ((angle_line_norm hv z).trans hz)
  obtain ⟨gap,est⟩ := bound n M ε hε he hs _ _ nz hi lo bk g
  constructor
  · exact differentiableAt_shifted_amplitude V m s u v i j p a c z sp nz
      (norm_pos_iff.mp ((half_pos rp).trans_le gap))
  · simp only [f,shiftedAmplitude,norm_div,norm_mul,norm_ofNat,pathBound]
    exact div_le_div₀ (by positivity) (est i j p a c) (by positivity)
      (mul_le_mul_of_nonneg_left wn (by norm_num))

/-- The normalized coefficient sampled by the two signs of the actual
angular integral has size-independent Cauchy estimates in every complex
direction of sup norm at most one. The long propagation phase is outside. -/
theorem physical_path_derivatives {ν : ℝ} (hν : 0<ν) :
    ∃ E r L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<r ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (θ x y s : ℝ),‖s‖=1 → ∀ v : ThreeAngles,‖v‖≤1 →
      ∀ (i j : Fin (n+1)) (p : ℕ) (a c : Bool) (d : ℕ),
        let V := cutMassContrast hν hε hs n M
        let m := physicalMassSq hν hε hs n M
        let f := fun z => shiftedAmplitude V m s (anglePoint θ x y) i j p a c (angleLine v z)
        ‖iteratedDeriv d f 0‖≤d.factorial * pathBound L r p / r^d := by
  obtain ⟨E,r,L,ep,sm,rp,lp,b⟩ := uniform_shifted_paths hν
  refine ⟨E,r,L,ep,sm,rp,lp,?_⟩
  intro n M inst ε hε he hs θ x y s sign v hv i j p a c d V m f
  have h := b n M ε hε he hs m (physical_mass_range hν hε hs n M) s sign _
    (angle_point_unit θ x y) v hv i j p a c
  have df : DifferentiableOn ℂ f (closedBall 0 r) :=
    fun z hz => (h z (mem_closedBall_zero_iff.mp hz)).1.differentiableWithinAt
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d rp (df.diffContOnCl_ball (Subset.refl _))
  intro z hz
  exact (h z (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hz))).2

end
end SlabHeat3D
