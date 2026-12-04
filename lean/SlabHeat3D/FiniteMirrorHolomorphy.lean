import SlabHeat3D.BulkSlitRoot
import SlabHeat3D.PhysicalPencilSynthesis
import Mathlib.Analysis.Complex.CauchyIntegral
namespace SlabHeat3D
open Complex Finset Set
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem differentiableAt_left_transfer {a : ℂ → ℕ → ℂ} {b : ℂ → ℂ} {z : ℂ}
    (ha : ∀ j,DifferentiableAt ℂ (fun v => a v j) z) (hb : DifferentiableAt ℂ b z) :
    ∀ j,DifferentiableAt ℂ (fun v => leftTransfer (a v) (b v) j) z
  | 0 => hb
  | 1 => differentiableAt_const _
  | j+2 => ((ha j).mul (differentiableAt_left_transfer ha hb (j+1))).sub (differentiableAt_left_transfer ha hb j)

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def finiteModeValue (k : Face M) (i j : Fin (n+1)) (J : ℕ) (z : ℂ) :=
  finiteMirrorGreen hν hε hs n M k z (contourSmallRoot (slabBulkMass hν hε hs n M k) z) i j J

theorem differentiableAt_finite_mirror (k : Face M) (i j : Fin (n+1)) (J : ℕ) {z : ℂ}
    (off : z∈offBulkBands (slabBulkMass hν hε hs n M k))
    (ha : slabFaceA hν hε hs n M k z (contourSmallRoot (slabBulkMass hν hε hs n M k) z)≠0) :
    DifferentiableAt ℂ (finiteModeValue hν hε hs k i j J) z := by
  let d := slabBulkMass hν hε hs n M k
  let r := contourSmallRoot d
  let u := fun v => slabTransfer hν hε hs n M k v
  have dp : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε (le_refl ε) hs k).1
  have rm : DifferentiableAt ℂ r z := (off_bands_root_derivative dp off).differentiableAt
  have rn : r z≠0 := (off_bands_root_spec dp off).1
  have um (s : ℕ) : DifferentiableAt ℂ (fun v => u v s) z := by
    apply differentiableAt_left_transfer _ (differentiableAt_const _ |>.sub differentiableAt_id)
    intro l; unfold normalCoefficient; split <;> fun_prop
  let A := fun v => slabFaceA hν hε hs n M k v (r v)
  let B := fun v => slabFaceB hν hε hs n M k v (r v)
  have am : DifferentiableAt ℂ A z := by
    change DifferentiableAt ℂ (fun v => r v^_*(u v _-r v*u v _)) z; fun_prop
  have bm : DifferentiableAt ℂ B z := by
    change DifferentiableAt ℂ (fun v => (r v)⁻¹^_*(r v*u v _-r v^2*u v _)) z; fun_prop (disch := assumption)
  change A z≠0 at ha
  have qm : DifferentiableAt ℂ (fun v => slabRoundTrip hν hε hs n M k v (r v)) z := by
    change DifferentiableAt ℂ (fun v => (B v/A v)^2*r v^(2*n)) z; fun_prop (disch := assumption)
  have fm : DifferentiableAt ℂ (fun v => slabNumerator hν hε hs n M k v (r v) i j) z := by
    change DifferentiableAt ℂ (fun v => r v*(1-r v^2)*(r v^_*(r v^_*u v _)*(r v^_*u v _))/A v^2) z
    have a2 := pow_ne_zero 2 ha; fun_prop (disch := assumption)
  apply fm.mul
  exact DifferentiableAt.fun_sum (fun p (_ : p∈range J) => qm.pow p)

/-- On a whole two-sided strip every finite reflection term is holomorphic
off its own two closed bands. This statement does not continue the cavity inverse. -/
theorem physical_finite_mirror_strip {ν : ℝ} (hν : 0<ν) :
    ∃ σ E : ℝ,0<σ ∧ 0<E ∧ 3*E<ν^4 ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (k : Face M) (i j : Fin (n+1)) (J : ℕ) (z : ℂ),|z.re|≤σ →
    z∈offBulkBands (slabBulkMass hν hε hs n M k) →
    DifferentiableAt ℂ (finiteModeValue hν hε hs k i j J) z := by
  obtain ⟨σ,E,δ,C,sp,Ep,sm,dp,_,bound⟩ := physical_face_scattering_strip hν
  refine ⟨σ,E,sp,Ep,sm,?_⟩
  intro n M inst ε hε he hs k i j J z strip off
  have dm : 0<slabBulkMass hν hε hs n M k := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  obtain ⟨r0,r1,rel⟩ := off_bands_root_spec dm off
  have a := (bound n M ε hε he hs k z _ strip r0 r1.le rel).1
  exact differentiableAt_finite_mirror hν hε hs k i j J off (norm_pos_iff.mp (dp.trans_le a))

end
end SlabHeat3D
