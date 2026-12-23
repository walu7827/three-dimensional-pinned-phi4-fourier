import SlabHeat3D.M4Read32
import SlabHeat3D.M4BrkInt
import SlabHeat3D.M4Descent

/-!
# M4: a descent through two old legs (le:gr-identities, second line)

graded.tex, proof of le:newest: "If one of the three read legs is old, choose a pair containing
it ...; the third leg is read and the momentum row returned at bounded cost." growing.tex, proof
of le:gr-identities: "a descent containing an old leg is read first through that pair"; with two
old legs "it is the time-square average of Lemma le:threeleg over the previous level".

For one term `Y_σ=∫_0^Nw e^{t𝖢}Ins_σx(t)dt` of the rise, the descent reads the slots `0,1,2`.
When two of them are old legs of the term (`rc_old_two`): the return column is the equal-site
reading of the three slots (`return_read_sq`), bounded through the old pair (`read3_le_two`,
rows of squared length `≤P`), and the old pair of the time-averaged rise is the time-square of
the same pair of `x` (`two_old_slab`): `∑_tRet(Y_σ)_t^2≤PK∫_0^N‖D_{s'}(t)x(t)‖^2`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The descent rows are the reading columns at time `0`. -/
theorem rdCol_zero_pos (k : Fin 2) (i : I) :
    rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some) k i=energyPositionRow (U)⁻¹ i := by
  simp only [rdCol,offCol]
  rw [show mflow (D) 0=ContinuousLinearMap.id ℝ _ by simp [mflow]; rfl]
  funext c
  rcases c with c|c <;> rfl

theorem posRow_length (i : I) : ∑ x,energyPositionRow (U)⁻¹ i x^2 ≤ physRowConst ν := by
  have := offCol_length hν hε hs false (fun j => some j) i
  simp only [offCol] at this
  have e : siteReadingRow (U)⁻¹ false i=energyPositionRow (U)⁻¹ i := by
    funext c; rcases c with c|c <;> rfl
  rw [e] at this
  simpa [dotProduct,sq] using this

/-- **A descent through two old legs of one rise term.** -/
theorem rc_old_two (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')
    (e : Fin 2 → Fin 3) (he : Injective e) (k0 : Fin 3) (hk0 : ∀ k,e k ≠ k0)
    (hold : ∀ k,firstThree d (e k)=riseRest σ (s2' k))
    (dd : J) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) :
    ∑ t,slotReturnColumn (U)⁻¹ (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))).ofLp t^2 ≤
      physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
        ∫ t in (0)..N,‖readML (prevSlots s2') (prevSlots_inj s2' hs2')
          (rdCol hν hε hs (fun k => t+0) (fun _ => false) (fun _ => some)) (x t)‖^2) := by
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  rw [return_read_sq,show (WithLp.toLp 2 Y.ofLp : Ten J (d+3))=Y from rfl]
  have h3 := read3_le_two (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i) k0 e he hk0
    (physRowConst_nonneg ν) (fun i => posRow_length hν hε hs i) dd Y
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (physRowConst_nonneg ν))
  have es : firstThree d ∘ e=oldSlots σ s2' := funext hold
  have ec : (fun k : Fin 2 => (fun (_ : Fin 3) (i : I) => energyPositionRow (U)⁻¹ i) (e k))=
      rdCol hν hε hs (fun _ => 0) (fun _ => false) (fun _ => some) := by
    funext k i; exact (rdCol_zero_pos hν hε hs k i).symm
  rw [ec,norm_readML_congr es _ (oldSlots_inj σ s2' hs2')]
  exact two_old_slab hν hε hs hn σ s2' hs2' dd hc hN decay _ _ _ x hx wt hwt hw1

end

end SlabHeat3D
