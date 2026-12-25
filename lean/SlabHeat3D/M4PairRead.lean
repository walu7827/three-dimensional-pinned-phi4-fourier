import SlabHeat3D.M4TrialGrades
import SlabHeat3D.SameSiteReturn
import SlabHeat3D.TimedReading

/-!
# M4: the two-leg term of a descent, read through the same-site readings

growing.tex, proof of le:gr-identities: "a descent containing an old leg is read first through
that pair". The two-leg term `3ε∑_s𝖣_sZ` of the Taylor field (`grade_desc`) returns two position
legs after reading them at one site (`two_leg_read_bound`); that same-site reading is the
zero-offset, zero-time reading `read193 ![1,1] U 0 (pairLayout s)` that `rec_read193_size` bounds
(`read193_same`). Hence `|∑_s𝖣_sZ|≤j^2(1+1/ν)^2β` with `β` the reading bound (`allPairs_read`).
-/

namespace SlabHeat3D
open Finset

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- **The same-site reading is the zero-offset reading.** -/
theorem read193_same {k : ℕ} (B : Matrix I I ℝ) (s : LegPair k) (p q : Bool) (K : ComplexSlots J k) :
    EulerSum.read193 ![Equiv.refl I,Equiv.refl I] B 0 (pairLayout s) ![p,q] K=sameSiteRead B⁻¹ s p q K := by
  rw [← timed_read_zero B s p q K]
  funext z
  simp only [EulerSum.read193,timedRead,EulerSum.readWeight193,readWeight]
  rfl

/-- **The two-leg term through the readings.** -/
theorem allPairs_read {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4) {k : ℕ}
    (K : ComplexSlots J (k+1)) {β : ℝ} (hb : 0 ≤ β)
    (read : ∀ {d : ℕ} (e : MarkLayout (k+1) d) (u v : Equiv.Perm I) (i c : Bool),
      cLength (EulerSum.read193 ![u,v] (hartreeEnergyRoot n M hν hg he hs) 0 e ![i,c] K) ≤ β) :
    cLength (allPairs (hartreeEnergyRoot n M hν hg he hs)⁻¹ K) ≤ ((k+1:ℕ):ℝ)^2*((1+1/ν)^2*β) := by
  set U := hartreeEnergyRoot n M hν hg he hs
  have each : ∀ s ∈ (univ : Finset (LegPair (k+1))),cLength (twoLegAction U⁻¹ s K) ≤ (1+1/ν)^2*β := fun s _ => by
    refine (two_leg_read_bound hν hg he hs s K).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← read193_same]
    exact read (pairLayout s) (Equiv.refl I) (Equiv.refl I) false false
  have := coeff_sum univ (fun s => twoLegAction U⁻¹ s K) _ each
  have e : allPairs U⁻¹ K=fun t => ∑ s ∈ (univ : Finset (LegPair (k+1))),twoLegAction U⁻¹ s K t := rfl
  rw [e]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [card_univ]; exact pair_count (k+1)

end SlabHeat3D
