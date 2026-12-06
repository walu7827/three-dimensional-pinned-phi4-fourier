import SlabHeat3D.Balance224Finite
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

variable {n M k l : ℕ} [NeZero M]
variable {B ν ε ℓ : ℝ}
variable (p : 0<ν) {α δ : ℝ}
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
open scoped Interval
variable (a : 0≤ε) (s : 3*ε<ν^4) (P Q : RealPoly211) (K : ℕ)
    (H : SlotLevel n M l 0) (w : ℝ → ℂ)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Z" => state214 U ε P Q K H
local notation "A" => drift214 U ε P Q
local notation "bₙ" => ((n:ℝ)*ε^2)
local notation "j₀" => fun i : ℕ => ((2*(l+i)+4:ℕ):ℝ)

theorem state224 (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (hn : 0<n) (hb : 0≤B) (lp : 0<ℓ) (ap : 0≤α) {t : ℝ} (tp : 0≤t) (i : ℕ)
    (h : ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z w i r ∨ v=deriv (Z w i) r →
      energy220 v (slots203 v (board211 P Q (energyDriftMatrix U)ᵀ))≤
        -energy220 v (slots203 v Λ)+j₀ i*δ*(((2*(l+i)+4).factorial:ℝ)*layerSize v^2)+t)
    {f g : ℝ → SlotLevel n M l i} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ r,deriv (Z w i) r=(n:ℝ) • slots203 (Z w i r) A-damping214 l K i • Z w i r+f r ∧
      deriv (Z (deriv w) i) r=(n:ℝ) • slots203 (Z (deriv w) i r) A-
        damping214 l K i • Z (deriv w) i r+g r) :
    (α+damping214 l K i-bₙ*δ*j₀ i)*mass222 B α (Z w i)+bₙ/ℓ*loss222 ν ℓ B α (Z w i)≤
      (∫ r in Icc (0:ℝ) B,work224 α (Z w i) f g r)+2*bₙ*t*B := by
  have cd := (contDiff_infty_iff_deriv.mp cw).2
  have sd := tsupport_deriv_subset.trans sw
  have e : deriv (Z w i)=Z (deriv w) i :=
    funext fun r => (state_deriv218 U ε P Q K H cw sw i r).deriv
  have d := state_deriv218 U ε P Q K H cd sd i
  refine finite224 p a s hn hb lp ap P Q tp (state_zero214 ..) ?_ (fun r =>
    (state_deriv218 U ε P Q K H cw sw i r).differentiableAt) ?_ ?_ cf cg ?_ h
  · rw [e,state_zero214]
  · rw [e]
    exact fun r => (d r).differentiableAt
  · rw [e,show deriv (Z (deriv w) i)=Z (deriv (deriv w)) i from funext fun r => (d r).deriv]
    exact state_cont214 U ε P Q K H (cd.continuous_deriv (by simp)) i
  · dsimp only
    intro r
    refine ⟨(eq r).1,?_⟩
    rw [e]
    exact (eq r).2

end
end SlabHeat3D.EulerSum
