import SlabHeat3D.QuarticHessian
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.Trajectory
/-! The original quartic Hessian scale in the finite-time variation estimate. -/
namespace SlabHeat3D.Bonded
open Set MeasureTheory
open scoped ContDiff BigOperators NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
private abbrev ev (i : Site n M) : Field n M →L[ℝ] ℝ := ContinuousLinearMap.proj i
private def bond (i j : Site n M) : Field n M →L[ℝ] ℝ := ev i - ev j
private def term (w : Field n M) (i j : Site n M) : Field n M →L[ℝ] ℝ :=
  (bond i j w) • bond i j

private def harmonicGrad (ν g : ℝ) (w : Field n M) : Field n M →L[ℝ] ℝ :=
  (∑ i, (ν^2*w i) • ev i) + g •
    ((∑ j : Fin n, ∑ a : Face M, bondW j • term w (j.succ,a) (j.castSucc,a)) +
      ∑ s : Site n M, (term w (s.1,shiftY s.2) s + term w (s.1,shiftZ s.2) s))

private theorem pot_direction (ν g ε : ℝ) (q w : Field n M) :
    fderiv ℝ (potential ν g ε) q w = harmonicGrad ν g w q + ∑ i, ε*(q i)^3*w i := by
  let γ := fun t : ℝ => q+t • w
  have hd : HasDerivAt γ w 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q)
  have hs (i : Site n M) : HasDerivAt (fun t => γ t i) (w i) 0 := (ev i).hasFDerivAt.comp_hasDerivAt 0 hd
  have hsite (i : Site n M) : HasDerivAt (fun t => ν^2*(γ t i)^2/2+ε*(γ t i)^4/4)
      (ν^2*w i*q i+ε*(q i)^3*w i) 0 := by
    convert ((((hs i).pow 2).const_mul (ν^2)).div_const 2).add ((((hs i).pow 4).const_mul ε).div_const 4) using 1
    simp [γ]; ring
  have he (i j : Site n M) : HasDerivAt (fun t => (γ t i-γ t j)^2) (2*(term w i j q)) 0 := by
    convert ((hs i).sub (hs j)).pow 2 using 1
    simp [γ,term,bond,ev]; ring
  have hn (j : Fin n) := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => (he (j.succ,a) (j.castSucc,a)).const_mul (bondW j))
  have ht := HasDerivAt.fun_sum (u:=Finset.univ) (fun s _ => (he (s.1,shiftY s.2) s).add (he (s.1,shiftZ s.2) s))
  have hv := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hsite i)).add
    (((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hn j)).add ht).const_mul (g/2))
  have hc : ContDiff ℝ 1 (potential (n:=n) (M:=M) ν g ε) := by unfold potential; fun_prop
  have hh := ((hc.differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have eq := hh.unique hv
  simp only [γ,zero_smul,add_zero] at eq
  rw [eq]
  simp only [harmonicGrad,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ev,ContinuousLinearMap.proj_apply,Finset.sum_add_distrib]
  simp_rw [←Finset.mul_sum]
  have two : ∀ f h : Fin n → ℝ,∑ x,f x*(2*h x)=2*∑ x,f x*h x := fun f h => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [two]
  ring

/-- The continuous linear drift of the slab with the on-site quartic coefficient set to zero. -/
def harmonicSlabDrift (ν g : ℝ) : Phase n M →L[ℝ] Phase n M :=
  let P₁ := ContinuousLinearMap.fst ℝ (Field n M) (Field n M)
  let P₂ := ContinuousLinearMap.snd ℝ (Field n M) (Field n M)
  P₂.prod (ContinuousLinearMap.pi (fun i => -((harmonicGrad ν g (Pi.single i 1)).comp P₁) - (friction i) • ((ev i).comp P₂)))

theorem physical_drift_split (ν g ε : ℝ) (x : Phase n M) :
    slabDrift ν g ε x = harmonicSlabDrift ν g x - (0,fun i => ε*(x.1 i)^3) := by
  apply Prod.ext
  · simp [slabDrift,harmonicSlabDrift]
  · ext i
    change -positionD i (energy ν g ε) x - friction i*x.2 i =
      -(harmonicGrad ν g (Pi.single i 1) x.1)-friction i*x.2 i-ε*(x.1 i)^3
    rw [positionD,position_energy_direction,pot_direction]
    classical
    simp [Pi.single_apply,sub_eq_add_neg]; ring

end
end SlabHeat3D.Bonded
