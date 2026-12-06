import SlabHeat3D.TimeSimplex
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

private theorem alternating_series {A : Type} [NormedRing A] [CompleteSpace A] (K : A) (r : ℝ)
    (h : ∀ j : ℕ, ‖K^j‖ ≤ r^j / (j.factorial:ℝ)) :
    Summable (fun j : ℕ => (-K)^j) := by
  apply (Real.summable_pow_div_factorial r).of_norm_bounded
  intro j
  rcases Nat.even_or_odd j with e|e
  · rw [e.neg_pow]
    exact h j
  · rw [e.neg_pow,norm_neg]
    exact h j

private theorem alternating_inverse {A : Type} [NormedRing A] (K : A)
    (h : Summable (fun j : ℕ => (-K)^j)) :
    (1+K)*(∑' j : ℕ,(-K)^j)=1 ∧ (∑' j : ℕ,(-K)^j)*(1+K)=1 := by
  simpa only [sub_neg_eq_add] using And.intro h.one_sub_mul_tsum_pow h.tsum_pow_mul_one_sub

/-- Both signs of time use the same alternating Neumann series. -/
def timeResolvent (p : 0<ν) (ℓ T : ℝ) (s : Bool) :=
  ∑' j : ℕ, (-timeVolterra p ℓ T s)^j

theorem time_neumann (p : 0<ν) (ℓ : ℝ) (ht : 0≤T) (s : Bool) :
    Summable (fun j : ℕ => (-timeVolterra p ℓ T s)^j) :=
  alternating_series _ _ (time_volterra_power p ℓ ht s)

theorem time_resolvent_right (p : 0<ν) (ℓ : ℝ) (ht : 0≤T) (s : Bool) :
    (1+timeVolterra p ℓ T s)*timeResolvent p ℓ T s=1 :=
  (alternating_inverse _ (time_neumann p ℓ ht s)).1

theorem time_resolvent_left (p : 0<ν) (ℓ : ℝ) (ht : 0≤T) (s : Bool) :
    timeResolvent p ℓ T s*(1+timeVolterra p ℓ T s)=1 :=
  (alternating_inverse _ (time_neumann p ℓ ht s)).2

end
end SlabHeat3D
