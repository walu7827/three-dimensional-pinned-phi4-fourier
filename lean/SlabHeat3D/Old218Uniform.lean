import SlabHeat3D.Old218Both
import SlabHeat3D.Old218Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- The two cases following R24 (217), uniformly before the factor ε. -/
theorem old_limit218 {ν : ℝ} (p : 0<ν) (P Q : RealPoly211) (k : ℕ)
    {B b C Z L X Y η : ℝ} (hb : 0<B) (bp : 0≤b) (hc : 0<C) (zp : 0≤Z)
    (xp : 0≤X) (yp : 0≤Y) (hp : 0<η) :
    ∀ᶠ n : ℕ in atTop,∀ M : ℕ,∀ [NeZero M],∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let W := hartreeEnergyRoot n M p zero_le_one a s
      let F := board211 P Q (energyDriftMatrix W)ᵀ
      let A := drift214 W ε P Q
      ∀ R : ℝ,0≤R → R≤(n:ℝ)*B → ε^2*R≤b → ‖F‖≤L →
      (∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6))) →
      (∀ t ∈ Icc (0:ℝ) R,outer215 W (NormedSpace.exp ((ε^2*t) • F)) 0 0 Z) →
      (∀ t ∈ Icc (0:ℝ) R,outer215 W (NormedSpace.exp (t • A)) 0 (t+0) Z) →
      ∀ w : ℝ → ℝ,Continuous w → (∀ t ∈ Icc (0:ℝ) R,|w t|≤1) →
      ∀ x : ℝ → ComplexSlots (SlabCoord (Site n M)) (k+1),Continuous x →
      (∀ t ∈ Icc (0:ℝ) R,layerSize (x t)≤X) →
      (∀ t ∈ Icc (0:ℝ) R,reads215 W 0 (x t) Y) →
      (∀ t ∈ Icc (0:ℝ) R,reads215 W t (x t) (Y*delay193 t)) →
      ∀ e : MarkLayout (k+3) (k+1),(∃ r : Fin 2,3≤(e (.inl r)).val) → ∀ σ c,
        size193 σ W 0 e c (∫ t in Icc (0:ℝ) R,w t •
          tensor214 (NormedSpace.exp (t • A)) (rawRise W⁻¹ (x t)))≤η := by
  have small : Tendsto (fun n => Real.exp (b*L)^(k+1)*Z*threeCost ν C*
      Real.sqrt (Y^2*mean217 B n)) atTop (𝓝 0) := by
    simpa using (((mean_zero217 hb).const_mul (Y^2)).sqrt.const_mul
      (Real.exp (b*L)^(k+1)*Z*threeCost ν C))
  filter_upwards [mixed_limit218 (L:=L) p P Q k bp hc zp xp yp hp,
    small.eventually_le_const hp,eventually_gt_atTop 0] with n mixed tiny hn
  intro M inst ε a s W F A R hr win scale op decay outer full w cw unit x cx size read delay e old σ c
  by_cases hit : touchesNew e
  · refine mixed M a s R scale op decay outer w cw unit x cx size read e ?_ σ c
    obtain ⟨r,hr⟩ := hit
    obtain ⟨v,hv⟩ := old
    refine ⟨r,hr,?_⟩
    fin_cases r <;> fin_cases v <;> first | exact hv | omega
  rcases hr.eq_or_lt with eq|pos
  · subst R
    simpa [integral_Icc_eq_integral_Ioc,size193,read193,cLength,cMass] using hp.le
  exact (both_old218 p a s P Q hn pos win hc bp zp yp op scale decay full cw unit cx delay e hit σ c).trans tiny

end
end SlabHeat3D.EulerSum
