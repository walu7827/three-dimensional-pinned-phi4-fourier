import SlabHeat3D.Decay226Bound
import SlabHeat3D.Decay226Cost
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
/-- R24 §7 after (226). The original smooth readout stays fixed while
the polynomial and the common subsequence in (222) vary with K. -/
theorem physical226 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y) :
    Tendsto (target222 p a B l y w) atTop (𝓝 0) := by
  let c := ℓ*sup224 p
  have cp : 0<c := mul_pos lp (sup_pos224 p)
  let α := 40*c+2
  have large : 40*c+1<α := by unfold α; linarith
  have ap : 0<α := by linarith
  obtain ⟨C,hc,b⟩ := physical225 p a scale hd aspect lp hb g hg u l P₀ Q₀ w cw sw ap
  obtain ⟨D,_,q⟩ := cost226 l lp.le cp large (show 0≤2*C/α by positivity)
    (show 0≤C*(2*C/α) by positivity)
  let Z := target222 p a B l y w
  have upper (K : ℕ) : limsup Z atTop≤gradeCost220 B*Real.exp (α*B)*(D*square226 K) := by
    obtain ⟨δ,dp,ds,_,h⟩ := b K
    obtain ⟨N,L,pos,init,step,sm,est⟩ := h y hy
    exact est.trans (mul_le_mul_of_nonneg_left (q K δ dp.le ds N L pos init step sm)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
  have zero : limsup Z atTop≤0 := by
    have e := ge_of_tendsto ((square_zero226.const_mul D).const_mul
      (gradeCost220 B*Real.exp (α*B))) (Eventually.of_forall upper)
    simpa only [mul_zero] using e
  have bd := bounded226 p a scale hd aspect lp hb g hg u l P₀ Q₀ w cw sw y hy
  rw [Metric.tendsto_nhds]
  intro t tp
  filter_upwards [eventually_lt_of_limsup_lt (zero.trans_lt tp) bd] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤Z n from norm_nonneg _)]
  exact h

end
end SlabHeat3D.EulerSum
