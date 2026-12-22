import SlabHeat3D.M4ReadFour
import SlabHeat3D.M4ReadAdjSlab

/-!
# M4: le:gr-read (iv) on the slab

growing.tex, le:gr-read (iv): "if `|J|=3` and `I∩J=∅` then
`∫_0^h|⟨g,D_IV^{(I)}(t)E_Jf⟩|dt≤C‖f‖‖g‖`, also with any time weight of
modulus at most one."

`E_J` inserts the equal-site physical columns `b^{q_k}_l` (position or
momentum) into the slots `J` and sums over the site `l`; `f=(f_l)_l` and
`‖f‖²=∑_l‖f_l‖²`. The input side is (i) (`slab_gr_read_ten`), the test side
the adjoint form of (iii) for `V_{j-3}` (`slab_gr_read_three_adj` with the
legs outside `I` and the pairs among them), joined by `pair_iv` and
`time_pairing2`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem slot_rest {j : ℕ} (s sJ : Fin 3 → Fin j) (hdis : ∀ k,sJ k ∉ Set.range s) :
    slotSet sJ ⊆ restSet s := by
  intro x hx
  obtain ⟨k,-,rfl⟩ := mem_image.mp hx
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨k',-,e⟩ := mem_image.mp h
  exact hdis k ⟨k',e⟩

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "A" => (energyDriftMatrix U)ᵀ
local notation "aP" => fun i => energyPositionRow U⁻¹ i
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem optInj_some : OptInj (fun l : I => some l) := fun i i' j h h' => by
  simp only [Option.some.injEq] at h h'; rw [h,h']

/-- The constant of (i). -/
def readC1 (ν C : ℝ) : ℝ := 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)

/-- The constant of the adjoint form of (iii), for `n₀=|S∖S^{(J)}|`, `n₁=|S^{(J)}|`, `n₂=|S|`. -/
def readC2 (ν ε C h : ℝ) (n₀ n₁ n₂ : ℕ) : ℝ :=
  2*(restK ν ε n₁ h^2*readC1 ν C)+
    2*h*(restK ν ε n₂ h*(13*(restK ν ε n₁ h*(|ε*3| *n₀*(2*pairQ ν C)))))^2

/-- **le:gr-read (iv) on the slab.** -/
theorem slab_gr_read_four {j : ℕ} (s : Fin 3 → Fin j) (hs3 : Injective s) (sJ : Fin 3 → Fin j)
    (hsJ : Injective sJ) (hdis : ∀ k,sJ k ∉ Set.range s) (d : J) {C h : ℝ} (hc : 0<C) (hh : 0 ≤ h)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (q : Fin 3 → Bool)
    (hεN : 6*(ε/ν^4)*(offPairs s).card ≤ 1) (w : ℝ → ℝ) (hw : Continuous w)
    (hw1 : ∀ t ∈ Set.Icc 0 h,|w t| ≤ 1) (f : PiLp 2 (fun _ : I => Ten J j))
    (g : EuclideanSpace ℝ (I × (Rest s → J))) :
    ∫ t in (0)..h,|w t*⟪g, readL s hs3 (fun k i => offCol U (p k) (τ k) i)
        (NormedSpace.exp (t • bI s aP A ε) (insJ sJ d (fun k l => siteReadingRow U⁻¹ (q k) l) f.ofLp))⟫| ≤
      (readC1 ν C+readC2 ν ε C h ((offPairs s) \ offS (offPairs s) sJ).card (offS (offPairs s) sJ).card
        (offPairs s).card)/2*‖f‖*‖g‖ := by
  have he : (fun k l => siteReadingRow U⁻¹ (q k) l)=fun k l => offCol U (q k) (fun l => some l) l := rfl
  rw [he]
  refine gr_read_four s hs3 sJ aP A ε hsJ hdis d _ _ hh w hw hw1 (fun K => ?_) (fun G => ?_) f g
  · simp_rw [norm_readL_sq]
    exact slab_gr_read_ten hν hε hs s hs3 hc hh decay p τ hτ K
  · refine (slab_gr_read_three_adj hν hε hs (restSet s) (offPairs s) (offPairs_sub s) (offPairs_rest s)
      sJ hsJ (slot_rest s sJ hdis) d hc hh decay q (fun _ l => some l) (fun _ => optInj_some) hεN G).trans
      (le_of_eq ?_)
    simp only [readC2,readC1]; ring

end

end SlabHeat3D
