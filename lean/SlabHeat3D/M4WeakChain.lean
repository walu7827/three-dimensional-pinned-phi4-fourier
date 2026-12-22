import SlabHeat3D.M4WeakRead
import SlabHeat3D.M4WeakSum

/-!
# M4: the iteration of le:gr-weak on the slab

growing.tex, proof of le:gr-weak: "use at degree `i=j+2h'` the parameters
`A_i=C_1(k+1)^5(11/10)^{h'}` and `h=ne^{-2A_i}` … For `C_1` large, `A_i`
absorbs `log E_i` and the fixed constants, and
`d_i(x)≤n^{-1/2}e^{2A_i}+e^{-A_i/2}d_{i+2}(x)`. Iterating, …".

`slab_weak_chain`: with `h=ne^{-2A_{h'}}` at the `h'`-th degree and
`E_{i}(2+L)≤e^{A_{h'}/2}`, `slab_weak_d` and `weak_step_absorb` give the
displayed inequality at every degree, and `weak_iter_geom` sums it:
`d_{i_0}≤15n^{-1/2}e^{2A_0}+e^{5A_0-5A_H}d_{i_0+H}`.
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
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε

theorem eps_sq_le {L : ℝ} (hn : 0<n) (hε' : ε ≤ L/Real.sqrt n) (hε : 0 ≤ ε) : ε^2*n ≤ L^2 := by
  have sn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h1 : ε*Real.sqrt n ≤ L := (le_div_iff₀ sn).mp hε'
  have h2 : 0 ≤ ε*Real.sqrt n := mul_nonneg hε sn.le
  have := pow_le_pow_left₀ h2 h1 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at this

/-- **The iteration of le:gr-weak on the slab.** The coefficients `x_k` of
`y` (degree `2k+2`) are symmetric with `O x_k=Π_{k+1}y`; at degree `i` the Gibbs
estimates hold with constant at most `r̄_i`, and the coefficient `x_k` and
`Π_k𝒦y` have norm at most `X_k` (the inverse Gram constant); `r̄`, `X` are
monotone, and `E_i` is taken with `r̄_{i+1}`, `X_{i+2}`. -/
theorem slab_weak_chain {i0 HH m : ℕ} (hm : i0+HH+2 ≤ m+1) (y : PS (2*(m+1)))
    (x : (k : ℕ) → SlotArray J (2*k+2)) (hx : ∀ k,SlotSymmetric (x k))
    (ex : ∀ k (hk : k ≤ m),(O U (x k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H))
    {rb : ℕ → ℝ} (hrbm : Monotone rb) (hDg : ∀ i : ℕ,i ≤ i0+HH → ∃ (r : ℝ)
      (O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)) (E : _)
      (Q : _),DiagonalGradeEstimate U ν 1 ε r O₁ E Q ∧ 0 ≤ r ∧ r ≤ rb i)
    (hεN : ∀ i,i ≤ i0+HH → 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1)
    {C : ℝ} (hc : 0<C) (decay : ∀ u ∈ Set.Icc (0:ℝ) n,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hn : 0<n) {X : ℕ → ℝ} (hXm : Monotone X) (hX : ∀ k,0 ≤ X k) {L A0 : ℝ} (hL : 0 ≤ L)
    (hε' : ε ≤ L/Real.sqrt n) (hA0 : 1 ≤ 4*A0)
    (hEA : ∀ h' < HH,weakE ν C L (rb (i0+h'+1)) (X (i0+h'+2)) (i0+h')*(2+L) ≤ Real.exp (A0*(11/10)^h'/2))
    (hnorm : ∀ k ≤ m,‖(WithLp.toLp 2 (x k) : Ten J (2*k+2))‖ ≤ X k)
    (hK : ∀ k (hk : k+1 ≤ m),1 ≤ k → ‖((GR m ⟨k+1,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ X k) :
    dRead U (WithLp.toLp 2 (x (i0+1)) : Ten J (2*(i0+1)+2)) ≤
      15*((Real.sqrt n)⁻¹*Real.exp (2*A0))+Real.exp (5*A0-5*(A0*(11/10)^HH))*
        dRead U (WithLp.toLp 2 (x (i0+HH+1)) : Ten J (2*(i0+HH+1)+2)) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hεn := eps_sq_le hn hε' hε
  have hA0' : 0 ≤ A0 := by linarith
  refine weak_iter_geom (fun h' => dRead U (WithLp.toLp 2 (x (i0+h'+1)) : Ten J (2*(i0+h'+1)+2))) hA0
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) HH fun h' hh' => ?_
  set A := A0*(11/10:ℝ)^h' with hAdef
  have hA : 0 ≤ A := by positivity
  set hstep := (n:ℝ)*Real.exp (-(2*A))
  have hpos : 0<hstep := by positivity
  have hle : hstep ≤ n := by
    have : Real.exp (-(2*A)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc hstep ≤ n*1 := mul_le_mul_of_nonneg_left this hnr.le
      _ = n := mul_one _
  obtain ⟨r,O₁,E₁,Q₁,hD,hr,hrb⟩ := hDg (i0+h') (by omega)
  obtain ⟨r₂,O₂,E₂,Q₂,hD₂,hr₂,hrb₂⟩ := hDg (i0+h'+1) (by omega)
  have dec : ∀ u ∈ Set.Icc (0:ℝ) hstep,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hle⟩
  have hrb' : r ≤ rb (i0+h'+1) := hrb.trans (hrbm (Nat.le_succ _))
  have Xm : ∀ k ≤ i0+h'+2,‖(WithLp.toLp 2 (x k) : Ten J (2*k+2))‖ ≤ X (i0+h'+2) :=
    fun k hk => (hnorm k (by omega)).trans (hXm hk)
  have hd := slab_weak_d hν hε hs (i:=i0+h') hc hpos dec hn m (by omega) y hr hr₂ hrb' hrb₂ hD hD₂
    (hεN _ (by omega)) (hx _) (ex _ (by omega)) (hx _) (ex _ (by omega)) (hx _) (ex _ (by omega)) (hX _) hεn hle
    (Xm _ (by omega)) (Xm _ (by omega)) (Xm _ (by omega)) ((hK _ (by omega) (by omega)).trans (hXm (by omega)))
  exact weak_step_absorb hnr hA (weakE_nonneg hν hc (hX _) (hr₂.trans hrb₂) _) hL hε hε'
    (dRead_nonneg _ _) (hEA h' hh') hd

end

end SlabHeat3D
