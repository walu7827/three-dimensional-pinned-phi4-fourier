import SlabHeat3D.RoundTripGeometry
import SlabHeat3D.ContourTransferBound
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

/-- Uniform data on the two vertical lines and at z=0. The transfer bound
holds on the entire slab, including propagation into the opposite boundary layer.
Choose the abscissa inside the face strip before taking the radial gap.
The coupling bound and transfer constants may depend on this choice. -/
theorem physical_contour_bounds_on_narrow_lines {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E δ C U q : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<δ ∧ 0<C ∧ 0<U ∧ 0<q ∧ q<1 ∧
      ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (z ρ : ℂ), (|z.re|=η ∨ z=0) → ρ≠0 → ‖ρ‖≤1 → bulkRelation (slabBulkMass hν hε hs n M k) z ρ →
      ‖ρ‖≤q ∧ δ≤‖slabFaceA hν hε hs n M k z ρ‖ ∧
      ‖slabRoundTrip hν hε hs n M k z ρ‖≤C*q^(2*n-4*(n/5)) ∧
      ∀ j,j≤n → ‖scaledTransfer ρ (slabTransfer hν hε hs n M k z) j‖≤U := by
  obtain ⟨σ,e,δ,T,sp,ep,sm,dp,tp,bound⟩ := physical_face_scattering_strip hν
  refine ⟨σ,sp,?_⟩
  intro η heta inside
  obtain ⟨q,hq,h1,gap⟩ := uniform_vertical_root_gap (sq_pos_of_pos hν) heta
  obtain ⟨H,hH,mass⟩ := cutoff_total_mass hν sm
  have den : 0<1-q^2 := sub_pos.mpr ((sq_lt_one_iff₀ hq.le).mpr h1)
  let E := min e (((1-q^2)/2)/H)
  have hE : 0<E := lt_min ep (div_pos (by positivity) hH)
  have Ee : E≤e := min_le_left _ _
  let D := ν^2+3*e*(1/ν^2)+8
  let K := 1+Real.sqrt (4+D)
  have kp : 0<K := by dsimp only [K]; positivity
  refine ⟨E,δ,(T/δ)^2,2*(1+K)/(1-q^2),q,hE,lt_of_le_of_lt (by linarith only [Ee]) sm,
    dp,by positivity,by positivity,hq,h1,?_⟩
  intro n M inst ε hε he hs k z ρ line hρ hr rel
  have se := he.trans Ee
  have di := physical_background_interval (n:=n) hν hε se hs k
  have strip : |z.re|≤η := line.elim Eq.le (by rintro rfl; simpa using heta.le)
  obtain ⟨a,_,b,_⟩ := bound n M ε hε se hs k z ρ (strip.trans inside) hρ hr rel
  have radial := gap _ di.1 z ρ (line.imp (fun e => e.ge) id) hr rel
  have Q := mirror_round_trip_bound (by omega : 4*(n/5)≤2*n) dp a b
  refine ⟨radial,a,Q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ρ) radial _) (by positivity)),?_⟩
  let V := cutMassContrast hν hε hs n M
  have hem : H*ε≤(1-q^2)/2 := by
    have e' : ε≤((1-q^2)/2)/H := he.trans (min_le_right _ _)
    linarith only [(le_div_iff₀ hH).mp e',mul_comm H ε]
  have sumV : (∑ r ∈ range (n+1),‖V r‖)≤(1-q^2)/2 := (mass n M ε hε se).trans hem
  have bk := bulk_boundary_factor_bound ((sq_nonneg ν).trans di.1) di.2 hρ hr rel
  intro j hj
  exact off_band_transfer_bound _ (1-z) ρ hρ hq.le h1 radial bk n V
    (fun _ h => bulk_coefficient_difference _ _ _ _ _ _ _ rel h) sumV j (by omega)

theorem physical_contour_bounds {ν : ℝ} (hν : 0<ν) :
    ∃ η E δ C U q : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<δ ∧ 0<C ∧ 0<U ∧ 0<q ∧ q<1 ∧
      ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (z ρ : ℂ), (|z.re|=η ∨ z=0) → ρ≠0 → ‖ρ‖≤1 → bulkRelation (slabBulkMass hν hε hs n M k) z ρ →
      ‖ρ‖≤q ∧ δ≤‖slabFaceA hν hε hs n M k z ρ‖ ∧
      ‖slabRoundTrip hν hε hs n M k z ρ‖≤C*q^(2*n-4*(n/5)) ∧
      ∀ j,j≤n → ‖scaledTransfer ρ (slabTransfer hν hε hs n M k z) j‖≤U := by
  obtain ⟨σ,sp,choose⟩ := physical_contour_bounds_on_narrow_lines hν
  obtain ⟨E,δ,C,U,q,data⟩ := choose σ sp le_rfl
  exact ⟨σ,E,δ,C,U,q,sp,data⟩

/-- At static frequency choose the small positive-frequency root of the
algebraically identical unshifted symbol. Negative real parts use z ↦ -z. -/
theorem contour_root_exists {d : ℝ} (hd : 0<d) {z : ℂ} (line : z.re≠0 ∨ z=0) :
    ∃ ρ : ℂ,ρ≠0 ∧ ‖ρ‖<1 ∧ bulkRelation d z ρ := by
  rcases line with h|h
  · rcases lt_or_gt_of_ne h with h|h
    · obtain ⟨ρ,h0,h1,eq⟩ := (unique_decaying_root hd.le (z:=-z) (by simpa using h)).exists
      exact ⟨ρ,h0,h1,by simpa only [bulkRelation,neg_sq] using eq⟩
    · exact (unique_decaying_root hd.le h).exists
  · subst z
    obtain ⟨ρ,h0,h1,eq⟩ := (unique_decaying_root (le_refl (0:ℝ)) (z:=(Real.sqrt d:ℂ)) (Real.sqrt_pos.mpr hd)).exists
    refine ⟨ρ,h0,h1,?_⟩
    have sq : (Real.sqrt d:ℂ)^2=(d:ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
    simpa [bulkRelation,sq] using eq

end
end SlabHeat3D
