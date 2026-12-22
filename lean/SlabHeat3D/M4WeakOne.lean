import SlabHeat3D.M4RiseH4
import SlabHeat3D.M4WeakStep

/-!
# M4: the single step of le:gr-weak on the slab

growing.tex, proof of le:gr-weak: write `𝖡^{(I)}x_i` as the equation
`𝖡_ix_i=-ε𝖱x_{i-2}+F_i` minus the same-degree pairs meeting `I`, and read with
`D_I`: "The first term costs `Ch^{-1/2}` by Lemma le:gr-read(i), the `F_i`
term `C√h‖F_i‖`, the same-degree pairs are integrated with (ii), and the rise
with (ii) or (iv)". With `F=𝖡x+ε𝖱a` (`slab_weak_one`):
`‖D_Ix‖≤h^{-1/2}√C₁‖x‖+√h√C₁‖F‖+13K_r‖x‖+ε(d+1)C_r‖a‖`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "A" => (energyDriftMatrix U)ᵀ
local notation "aP" => fun i => energyPositionRow U⁻¹ i

/-- `C₁` of le:gr-read (i) along `V^{(I)}`. -/
def weakC1 (ν ε C h : ℝ) (N : ℕ) : ℝ :=
  restK ν ε N h^2*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C))

/-- `K_r` of the same-degree pairs meeting `I`. -/
def weakKr (ν ε C h : ℝ) (N N' : ℕ) : ℝ :=
  restK ν ε N h*(|ε*3| *N'*(pairQ ν C*(2*legC ν ε)))

/-- **The single step of le:gr-weak on the slab.** For any `x` of degree
`d+3` and symmetric `a` of degree `d+1`, with `F=𝖡x+ε𝖱a`. -/
theorem slab_weak_one {d : ℕ} (sl : Fin 3 → Fin (d+3)) (hsl : Injective sl) (dd : J) {C h : ℝ} (hc : 0<C)
    (hh : 0<h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hεN : 6*(ε/ν^4)*(pairs (d+3)).card ≤ 1) (x : Ten J (d+3)) {a : SlotArray J (d+1)}
    (ha : SlotSymmetric a) :
    ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i) x‖ ≤
      (Real.sqrt h)⁻¹*Real.sqrt (weakC1 ν ε C h (offPairs sl).card)*‖x‖+
      Real.sqrt h*Real.sqrt (weakC1 ν ε C h (offPairs sl).card)*
        ‖bOp (j:=d+3) aP A ε x+ε • (WithLp.toLp 2 (slotRaise U⁻¹ a) : Ten J (d+3))‖+
      13*weakKr ν ε C h (offPairs sl).card (pairs (d+3) \ offPairs sl).card*‖x‖+
      ε*((d:ℝ)+1)*riseC ν ε C h (pairs (d+3)).card*‖(WithLp.toLp 2 a : Ten J (d+1))‖ := by
  set R := readL sl hsl (fun k i => offCol U (p k) (τ k) i)
  set B0 := bI sl aP A ε
  set B := bOp (j:=d+3) aP A ε
  set V : Ten J (d+3) := WithLp.toLp 2 (slotRaise U⁻¹ a)
  have hεR : 6*(ε/ν^4)*(offPairs sl).card ≤ 1 := by
    refine le_trans ?_ hεN
    have : ((offPairs sl).card : ℝ) ≤ (pairs (d+3)).card := by exact_mod_cast card_le_card (offPairs_sub sl)
    have : 0 ≤ ε/ν^4 := by positivity
    nlinarith
  have hC : 0 ≤ weakC1 ν ε C h (offPairs sl).card := by
    unfold weakC1; have := physRowConst_nonneg ν; have := (EulerSum.mixed_cost_pos (ν:=ν) hc).le; positivity
  have hC₄ : 0 ≤ ε*((d:ℝ)+1)*riseC ν ε C h (pairs (d+3)).card*‖(WithLp.toLp 2 a : Ten J (d+1))‖ := by
    have := riseC_nonneg (ν:=ν) (ε:=ε) hc hh.le (pairs (d+3)).card; positivity
  have hB : B0 x=(B x+ε • V)+(-((B-B0) x))+(-(ε • V)) := by
    rw [ContinuousLinearMap.sub_apply]; abel
  have h1 : ∀ v,∫ t in (0)..h,‖R (NormedSpace.exp (t • B0) v)‖^2 ≤ weakC1 ν ε C h (offPairs sl).card*‖v‖^2 :=
    fun v => (slab_read_vI hν hε hs sl hsl dd hc hh.le decay p τ hτ hεR v).trans (le_of_eq (by
      unfold weakC1; ring))
  have h2 : ∫ t in (0)..h,‖R (NormedSpace.exp (t • B0) (-((B-B0) x)))‖ ≤
      13*weakKr ν ε C h (offPairs sl).card (pairs (d+3) \ offPairs sl).card*‖x‖ := by
    simp only [map_neg,norm_neg]
    exact (slab_meet_int hν hε hs sl hsl dd hc hh.le decay p τ hτ hεN x).trans (le_of_eq (by unfold weakKr; ring))
  have h4 : ∀ g,∫ t in (0)..h,|(1-t/h)*inner ℝ g (R (NormedSpace.exp (t • B0) (-(ε • V))))| ≤
      (ε*((d:ℝ)+1)*riseC ν ε C h (pairs (d+3)).card*‖(WithLp.toLp 2 a : Ten J (d+1))‖)*‖g‖ := by
    intro g
    have hw1 : ∀ t ∈ Set.Icc 0 h,|1-t/h| ≤ 1 := by
      intro t ht
      have : t/h ≤ 1 := (div_le_one hh).mpr ht.2
      have : 0 ≤ t/h := div_nonneg ht.1 hh.le
      rw [abs_le]; constructor <;> linarith
    have e : -(ε • V)=(-ε) • V := (neg_smul ε V).symm
    rw [e]
    refine (rise_h4 hν hε hs sl hsl ha dd hc hh.le decay p τ hτ hεN (fun t => 1-t/h)
      (continuous_const.sub (continuous_id.div_const h)) hw1 (-ε) g).trans (le_of_eq ?_)
    rw [abs_neg,abs_of_nonneg hε]
  exact weak_step B0 R hh hC hC₄ x _ _ _ hB h1 h2 h4

end

end SlabHeat3D
