import SlabHeat3D.ScalarVelocity
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

theorem physical_mass_close {η : ℝ} (he : ε≤η*ν^2/3) (n M : ℕ) [NeZero M] :
    physicalMassSq hν hε hs n M∈Set.Icc (ν^2) (ν^2+η) := by
  obtain ⟨_,b,_⟩ := physical_periodic_hartree_value hν (by norm_num : (0:ℝ)≤1) hε n M hs
  refine ⟨(physical_mass_range hν hε hs n M).1,?_⟩
  unfold physicalMassSq
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left b (show 0≤3*ε by positivity)).trans
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0<ν^2)]
  linarith only [he]

def imageCost (J H : ℕ) (L r : ℝ) :=
  ((nearImages H).card:ℝ)^2*waveMass J L r*spectralMass r^3

theorem image_cost_nonneg (J H : ℕ) {L r : ℝ} (lp : 0<L) (rp : 0<r) :
    0≤ imageCost J H L r :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (wave_mass_nonneg J lp rp))
    (pow_nonneg (spectral_mass_pos r).le _)

/-- No angular integral with a size-dependent amplitude remains on the
right. The mass is the one selected by this very slab. -/
theorem site_images_from_scalar {r L D : ℝ} (rp : 0<r) (lp : 0<L) (dp : 0≤D)
    (i j : Site n M) (J H : ℕ) (t : ℝ)
    (amp : ∀ (s : ℝ),‖s‖=1 → ∀ (a b : Fin (n+1)) (p : ℕ) (u v : Bool),
      TripleStrip r (pathBound L r p) (angularAmplitude (cutMassContrast hν hε hs n M)
        (physicalMassSq hν hε hs n M) s a b p u v))
    (scalar : ∀ b k,‖scalarKernel (physicalMassSq hν hε hs n M) (waveSign b) t k‖≤D) :
    ‖siteImages hν hε hs i j J H t‖≤ imageCost J H L r*D := by
  have mp := (sq_pos_of_pos hν).trans_le (physical_mass_range hν hε hs n M).1
  have one (l h : ℤ) :
      ‖∑ b : WaveIndex J,continuousImage (physicalWave hν hε hs i j t b) l h‖≤
        waveMass J L r*spectralMass r^3*D := by
    unfold waveMass
    rw [sum_mul,sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro b _
    have sign : ‖waveSign b.1‖=1 := by unfold waveSign; split <;> simp
    exact scalar_kernel_transfer rp (by unfold pathBound; positivity) dp mp _ _ t _ _ _ _ _
      (amp _ sign j.1 i.1 b.2.1.val b.2.2.1 b.2.2.2) (scalar b.1) l h
  let x := i.2-j.2
  let g := fun v u => ∑ b : WaveIndex J,continuousImage (physicalWave hν hε hs i j t b)
    (imageIndex x.1 u) (imageIndex x.2 v)
  have row (v) : ‖∑ u ∈ nearImages H,g v u‖≤
      ∑ _u ∈ nearImages H,waveMass J L r*spectralMass r^3*D :=
    (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => one _ _))
  change ‖∑ v ∈ nearImages H,∑ u ∈ nearImages H,g v u‖≤_
  apply ((norm_sum_le _ _).trans (sum_le_sum (fun v _ => row v))).trans_eq
  simp only [sum_const,nsmul_eq_mul,imageCost]
  ring

end
end SlabHeat3D
