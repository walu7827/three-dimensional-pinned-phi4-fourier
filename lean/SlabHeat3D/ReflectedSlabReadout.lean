import SlabHeat3D.CutoffScatteringAmplitudes
namespace SlabHeat3D
open Matrix Complex MeasureTheory Set
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "L" => Fin (n+1)
local notation "S" => Site n M

theorem complex_face_reconstruction (f : Face M → ℂ) (x : Face M) :
    (∑ k : Face M,faceCharacter k (-x)*(∑ a : Face M,faceCharacter k a*f a))=(M:ℂ)^2*f x := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  have e (y : Face M) : (∑ k : Face M,faceCharacter k (-x)*(faceCharacter k y*f y))=
      (if y=x then (M:ℂ)^2 else 0)*f y := by
    simp_rw [←mul_assoc,←face_character_add,←Finset.sum_mul,face_character_orthogonality]
    simp only [show -x+y=y-x by abel,sub_eq_zero]
  simp_rw [e]; simp [ite_mul]

/-- Back at the actual pair of sites. Fourier synthesis retains the counting
measure, all transverse modes, and the phase of the displacement. -/
theorem physical_cutoff_reflected_synthesis {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) {z : ℂ} (hz : 0<z.re) (i j : S) :
    let hg : (0:ℝ)≤1 := by norm_num
    let v := cutoffLayers n M hν hg hε hs R
    (M:ℂ)^2*timeLaplace z (fun t => (cutoffPositionReading n M hν hg hε hs R t i j:ℂ))=
      ∑ k : Face M,faceCharacter k (i.2-j.2)*
        ((reflectedGreenValue ν ε v k 0 j.1 i.1-reflectedGreenValue ν ε v k z j.1 i.1)/z) := by
  intro hg v
  let x := fun t s => cutoffPositionReading n M hν hg hε hs R t i s
  let G := fun k : Face M => (reflectedGreenValue ν ε v k 0 j.1 i.1-reflectedGreenValue ν ε v k z j.1 i.1)/z
  let f := fun a : Face M => timeLaplace z (fun t => (x t (j.1,a):ℂ))
  have inte (a : Face M) : IntegrableOn (fun t => laplaceWeight z t*(x t (j.1,a):ℂ)) (Ioi (0:ℝ)) :=
    native_position_laplace_integrable hν hg hε (cutoff_profile_nonneg
      (fun t => ((physical_hartree_self_consistent hν hg hε hs).1 t).1.le)
      (physical_periodic_hartree_value hν hg hε n M hs).1.le R) (native_green_path_solves _ i) hz _
  have modes (k : Face M) : (∑ a : Face M,faceCharacter k a*f a)=G k*faceCharacter k i.2 := by
    have h := (physical_cutoff_reflected_resolvent hν hε hs R hz k i j.1).2.2
    change timeLaplace z (fun t => ∑ a : Face M,faceCharacter k a*(x t (j.1,a):ℂ))=_ at h
    rwa [laplace_finite_sum z (fun a t => (x t (j.1,a):ℂ)) _ inte] at h
  have recov := complex_face_reconstruction f j.2
  simp_rw [modes] at recov
  change (M:ℂ)^2*f j.2=∑ k,faceCharacter k (i.2-j.2)*G k
  rw [←recov]; apply Finset.sum_congr rfl; intro k _
  rw [sub_eq_add_neg,face_character_add]; ring

end
end SlabHeat3D
