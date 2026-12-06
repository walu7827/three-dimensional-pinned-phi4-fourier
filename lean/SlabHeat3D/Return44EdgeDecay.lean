import SlabHeat3D.Return44DecayingLeg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "Vol" => slabVolume n M

local notation "Quad" => J → J → ℂ

theorem edge44_small_factor {A B : S → S → ℂ} {D K : ℝ} (d : 0≤D) (k : 0≤K)
    (a : ∀ i l,‖A i l‖≤D) (b : ReturnFrame B K) :
    rowHS (fun i l => A i l*B i l)≤Real.sqrt Vol*(D*K) := by
  have vp := slab_volume_pos (n:=n) (M:=M)
  apply (sq_le_sq₀ (row_hs_nonneg _) (by positivity)).mp
  rw [row_hs_sq,mul_pow,Real.sq_sqrt vp.le,mul_pow]
  have card : (Fintype.card S:ℝ)=Vol := by simp [Site,slabVolume,area,pow_two]
  calc
    _ ≤ ∑ _ : S,D^2*K^2 := by
      refine sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (coeff_nonneg _) (return_frame_column (return_frame_flip k b) i) 2
      rw [c_length_sq,cMass] at h
      apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg D))
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (a i l) 2) (sq_nonneg _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,card]

def edgeCost44 (ν C K : ℝ) := newLegCost ν 1 C*(K*K+K)

theorem edge_cost44_nonneg {C K : ℝ} (c : 0<C) (k : 0≤K) : 0≤edgeCost44 ν C K :=
  mul_nonneg (new_leg_cost_pos zero_le_one c).le (by positivity)

/-- At most one label can be the exceptional row. This is the
integrable edge estimate before any of the six contractions. -/
theorem edge44_decay (A : Quad) {C K t : ℝ} (c : 0<C) (k : 0≤K) (ht : 0≤t)
    (decay : ∀ r ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (rows : ∀ j,ReturnFrame (native44 U A t j) K) (q : ReturnFrame (cov44 U) K)
    (v : Fin 4) (w : Fin 3) :
    rowHS (edge44 (native44 U A t) (cov44 U) v w)≤
      Real.sqrt Vol*(edgeCost44 ν C K*markDecay t) := by
  have p := mul_nonneg (new_leg_cost_pos (ν:=ν) zero_le_one c).le (mark_decay_pos ht).le
  have d (b i l) := new_leg_entry_bound hν zero_le_one he hs ht c.le decay b i l
  unfold edge44 edgeCost44
  by_cases h : v≠3
  · have u (i l) : ‖returnMomentum (native44 U A t v) i l‖≤newLegCost ν 1 C*markDecay t := by
      rw [(decaying_leg44 hν he hs A t v h i l).1,Complex.norm_real,Real.norm_eq_abs]
      exact d true i l
    refine (edge44_small_factor p (mul_nonneg k k) u
      (return_frame_join k k (rows (pairedTail v w)) q)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k) p).trans_eq (by ring)
  · have a : pairedTail v w≠3 := by
      have m : pairedTail v w ∈ univ.map (pairedTail v) := mem_map.mpr ⟨w,mem_univ _,rfl⟩
      rw [paired_tail_map,mem_erase] at m
      exact fun eq => m.1 (eq.trans (not_ne_iff.mp h).symm)
    have u (i l) : ‖rowJoin (native44 U A t (pairedTail v w)) (cov44 U) i l‖≤
        newLegCost ν 1 C*markDecay t := by
      rw [(decaying_leg44 hν he hs A t _ a i l).2,Complex.norm_real,Real.norm_eq_abs]
      exact d false i l
    simp_rw [mul_comm (returnMomentum _ _ _)]
    refine (edge44_small_factor p k u (return_momentum_columns k (rows v))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg k k)) p).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
