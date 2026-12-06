import SlabHeat3D.Balance224State
import SlabHeat3D.Balance224Seed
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
local notation "bₙ" => ((n:ℝ)*ε^2)
local notation "j₀" => fun i : ℕ => ((2*(l+i)+4:ℕ):ℝ)

def rhs224 (zero : ℝ) (next : ℕ → ℝ) : ℕ → ℝ
  | 0 => zero
  | i+1 => next i

theorem stage224 (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (hn : 0<n) (hb : 0≤B) (lp : 0<ℓ) (ap : 0≤α) {t : ℝ} (tp : 0≤t) (i : ℕ)
    (h : ∀ r ∈ Icc (0:ℝ) B,∀ v,v=Z w i r ∨ v=deriv (Z w i) r →
      energy220 v (slots203 v (board211 P Q (energyDriftMatrix U)ᵀ))≤
        -energy220 v (slots203 v Λ)+j₀ i*δ*(((2*(l+i)+4).factorial:ℝ)*layerSize v^2)+t)
    {R : ℝ} (size : layerSize H≤R) :
    (α+damping214 l K i-bₙ*δ*j₀ i)*mass222 B α (Z w i)+bₙ/ℓ*loss222 ν ℓ B α (Z w i)≤
      rhs224 (seedCost224 B R (2*l+4) w*norm222 B α (Z w 0))
        (fun q => transfer223 U ε B α (Z w q) (Z w (q+1))) i+2*bₙ*t*B := by
  have cd := cw.continuous_deriv (by simp)
  have c := state_cont214 U ε P Q K H cw.continuous
  have v := state_cont214 U ε P Q K H cd
  have e (q : ℕ) : deriv (Z w q)=Z (deriv w) q :=
    funext fun r => (state_deriv218 U ε P Q K H cw sw q r).deriv
  cases i with
  | zero =>
    have b := state224 p a s P Q K H w cw sw hn hb lp ap tp 0 h
      (cw.continuous.smul (continuous_const (y:=H))) (cd.smul (continuous_const (y:=H)))
      (fun r => ⟨(input214 U ε P Q K H cw.continuous r).deriv,
        (input214 U ε P Q K H cd r).deriv⟩)
    exact b.trans (add_le_add (seed224 ap (c 0) (by rw [e]; exact v 0) w cw.continuous cd size) le_rfl)
  | succ i =>
    let R₀ : SlotLevel n M l i → SlotLevel n M l (i+1) := complexRaise U⁻¹
    have cr : Continuous R₀ := complex_raise_continuous _
    have b := state224 p a s P Q K H w cw sw hn hb lp ap tp (i+1) h
      (continuous_const (y:=(n:ℝ)*ε) |>.smul (cr.comp (c i)))
      (continuous_const (y:=(n:ℝ)*ε) |>.smul (cr.comp (v i)))
      (fun r => ⟨(rise214 U ε P Q K H cw.continuous i r).deriv,
        (rise214 U ε P Q K H cd i r).deriv⟩)
    simp only [rhs224,transfer223,work224,e,Function.comp_apply,R₀,
      map_smul,smul_eq_mul] at b ⊢
    exact b

end
end SlabHeat3D.EulerSum
