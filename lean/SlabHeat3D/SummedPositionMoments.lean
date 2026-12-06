import SlabHeat3D.GibbsPositions

namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "H" => energy (n:=n) (M:=M) ν g ε
local notation "G" => gibbs n M ν g ε

/-- The full force tested by an odd power of the displacements dominates
the pinning part. This uses each original harmonic bond with its actual
multiplicity and never discards a signed cross term without proving its sign. -/
theorem power_force_lower (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (k : ℕ) (x : Phase n M) :
    ν^2*(∑ i,x.1 i^(2*k+2))≤ ∑ i,x.1 i^(2*k+1)*positionD i (energy ν g ε) x := by
  let w : Field n M := fun i => x.1 i^(2*k+1)
  have hb := fderiv_phase_sum (energy ν g ε) x (w,0)
  change fderiv ℝ (energy ν g ε) (x.1,x.2) (w,0)=_ at hb
  rw [position_energy_direction] at hb
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at hb
  rw [potential_direction_explicit] at hb
  have hh : Odd (2*k+1) := ⟨k,rfl⟩
  have hEdge (i j : Site n M) : 0≤(x.1 j-x.1 i)*(w j-w i) := by
    rcases le_total (x.1 i) (x.1 j) with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hh.strictMono_pow.monotone h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hh.strictMono_pow.monotone h))
  have hPin (i : Site n M) :
      ν^2*x.1 i^(2*k+2)≤ν^2*x.1 i*w i+ε*x.1 i^3*w i := by
    have he : 0≤ε*(x.1 i)^(2*(k+2)) := mul_nonneg hε (by rw [Nat.mul_comm 2 _,pow_mul]; exact sq_nonneg _)
    have e : ν^2*x.1 i*w i+ε*x.1 i^3*w i=ν^2*x.1 i^(2*k+2)+ε*(x.1 i)^(2*(k+2)) := by
      dsimp only [w]; rw [show 2*(k+2)=3+(2*k+1) by omega,pow_add,show 2*k+2=(2*k+1)+1 by omega,pow_succ]; ring
    rw [e]; linarith only [he]
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin n) _ => Finset.sum_nonneg (s:=Finset.univ) (fun (b : Face M) _ => hEdge (j.castSucc,b) (j.succ,b)))
  have ht := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Site n M) _ => add_nonneg (hEdge i (i.1,shiftY i.2)) (hEdge i (i.1,shiftZ i.2)))
  change ν^2*(∑ i,x.1 i^(2*k+2))≤ ∑ i,w i*positionD i (energy ν g ε) x
  rw [←hb,Finset.mul_sum]; exact (Finset.sum_le_sum (fun i _ => hPin i)).trans (le_add_of_nonneg_right (mul_nonneg hg (add_nonneg hn ht)))

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- Uniform recurrence for the total even displacement moments of the
interacting Gibbs slab, with neither a mixing nor a Poincaré hypothesis. -/
theorem gibbs_even_position_step (k : ℕ) :
    ν^2*(∫ x : Phase n M, ∑ i,x.1 i^(2*k+2) ∂G) ≤
      ((2*k:ℕ)+1:ℝ)*∫ x : Phase n M,∑ i,x.1 i^(2*k) ∂G := by
  let P := fun a (i : Site n M) (x : Phase n M) => x.1 i^a
  let F := fun (i : Site n M) (x : Phase n M) => x.1 i^(2*k+1)*positionD i H x
  have hi (a : ℕ) (i : Site n M) : Integrable (P a i) G := (gibbs_position_power_ibp hν hg hε i a).1
  have hf (i : Site n M) : Integrable (F i) G := (gibbs_position_power_ibp hν hg hε i (2*k)).2.1
  have hmono := integral_mono ((integrable_finset_sum _ (fun i _ => hi (2*k+2) i)).const_mul (ν^2))
    (integrable_finset_sum _ (fun i _ => hf i)) (fun x => power_force_lower ν hg hε k x)
  change (∫ x : Phase n M, ν^2*(∑ i,P (2*k+2) i x) ∂G) ≤ ∫ x,∑ i,F i x ∂G at hmono
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hf i)] at hmono
  have eq (i) : (∫ x,F i x ∂G)=((2*k:ℕ)+1:ℝ)*∫ x,P (2*k) i x ∂G := (gibbs_position_power_ibp hν hg hε i (2*k)).2.2
  simp_rw [eq] at hmono
  rw [←Finset.mul_sum,←integral_finset_sum _ (fun i _ => hi (2*k) i)] at hmono
  exact hmono

/-- All even moments summed over sites are bounded by the corresponding
independent Gaussian moment times the number of actual sites. -/
theorem gibbs_even_position_sum (k : ℕ) :
    (ν^2)^k*(∫ x : Phase n M,∑ i,x.1 i^(2*k) ∂G)≤
      (∏ j ∈ Finset.range k,((2*j:ℕ)+1:ℝ))*(Fintype.card (Site n M):ℝ) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  induction k with
  | zero => simp
  | succ k ih =>
    let m := fun k => ∫ x : Phase n M,∑ i,x.1 i^(2*k) ∂G
    have hs := gibbs_even_position_step (n:=n) (M:=M) hν hg hε k
    change ν^2*(∫ x : Phase n M,∑ i,x.1 i^(2*k+2) ∂G)≤_*m k at hs
    rw [show 2*k+2=2*(k+1) by omega] at hs
    change ν^2*m (k+1)≤_*m k at hs
    rw [pow_succ,Finset.prod_range_succ]
    change ((ν^2)^k*ν^2)*m (k+1)≤_
    have h1 := mul_le_mul_of_nonneg_left hs (pow_nonneg (sq_nonneg ν) k)
    have h2 := mul_le_mul_of_nonneg_left ih (show 0≤((2*k:ℕ)+1:ℝ) by positivity)
    change _*((ν^2)^k*m k)≤_ at h2
    linarith only [h1,h2]

end
end SlabHeat3D
