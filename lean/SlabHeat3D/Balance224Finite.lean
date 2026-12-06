import SlabHeat3D.Balance224Integrate
import SlabHeat3D.Balance224Row
import SlabHeat3D.Balance224Rates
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
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
local notation "F" => (Nat.factorial (k+1):ℝ)
variable {B ν ε ℓ : ℝ}
variable (p : 0<ν) {α δ : ℝ}
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "j" => ((k+1:ℕ):ℝ)
open scoped Interval

private theorem add224 {a b d e J₀ t w m m' l l' v v' f f' : ℝ}
    (lp : 0<ℓ) (wp : 0≤w) (wu : w≤1) (bt : 0≤b*t)
    (h : v≤(b*e*J₀-d)*m-b*l+f+b*t)
    (q : v'≤(b*e*J₀-d)*m'-b*l'+f'+b*t) :
    (a+d-b*e*J₀)*(w*(m+m'))+b/ℓ*(ℓ*w*(l+l'))+
      (w*(v-a*m)+w*(v'-a*m'))≤w*(f+f')+2*b*t := by
  rw [←mul_assoc (b/ℓ) (ℓ*w),←mul_assoc (b/ℓ) ℓ w,div_mul_cancel₀ _ lp.ne']
  linarith only [mul_le_mul_of_nonneg_left h wp,mul_le_mul_of_nonneg_left q wp,
    mul_le_of_le_one_left bt wu]

include p in
theorem finite224 (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
    (hb : 0≤B) (lp : 0<ℓ) (ap : 0≤α) (P Q : RealPoly211) {d t : ℝ} (tp : 0≤t)
    {x f g : ℝ → X} (z : x 0=0) (dz : deriv x 0=0)
    (dx : Differentiable ℝ x) (dd : Differentiable ℝ (deriv x))
    (cd : Continuous (deriv (deriv x))) (cf : Continuous f) (cg : Continuous g)
    (eq : let U := hartreeEnergyRoot n M p zero_le_one a s
          let A := drift214 U ε P Q
          ∀ r,deriv x r=(n:ℝ) • slots203 (x r) A-d • x r+f r ∧
            deriv (deriv x) r=(n:ℝ) • slots203 (deriv x r) A-d • deriv x r+g r)
    (h : let U := hartreeEnergyRoot n M p zero_le_one a s
         ∀ r ∈ Icc (0:ℝ) B,∀ v,v=x r ∨ v=deriv x r →
           energy220 v (slots203 v (board211 P Q (energyDriftMatrix U)ᵀ))≤
             -energy220 v (slots203 v Λ)+j*δ*(F*layerSize v^2)+t) :
    let b := (n:ℝ)*ε^2
    (α+d-b*δ*j)*mass222 B α x+b/ℓ*loss222 ν ℓ B α x≤
      (∫ r in Icc (0:ℝ) B,work224 α x f g r)+2*b*t*B := by
  have cx := dx.continuous
  have cv := dd.continuous
  refine integrate224 hb (mass_cont224 α cx cv) (loss_cont224 ν ℓ α cx cv)
    (boundary_cont224 α cx cv) (boundary_cont224 α cv cd) (work_cont224 α cx cv cf cg)
    (clock224 hb z dx cv α) (clock224 hb dz dd cd α) ?_
  intro r hr
  exact add224 lp (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (show -2*α*r≤0 by nlinarith [mul_nonneg ap hr.1]))
    (mul_nonneg (by positivity) tp)
    (row224 p a s hn P Q _ _ _ (eq r).1 (h r hr _ (Or.inl rfl)))
    (row224 p a s hn P Q _ _ _ (eq r).2 (h r hr _ (Or.inr rfl)))

end
end SlabHeat3D.EulerSum
