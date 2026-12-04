import SlabHeat3D.PathPortIdentity
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

/-- The actual qp impulse starts at zero. Its time derivative is pp.
This makes the position convolution a pathwise ordinary integral. -/
def positionResponse (i : I) (o : BathPort M) (t : ℝ) : BackwardResponse t where
  q := fun r => qpLeg U (t-r) i (heatSite o)
  p := fun r => ppLeg U (t-r) i (heatSite o)
  end_zero := by rw [sub_self,qpLeg,physical_hartree_state_initial hν hg he hs]; rfl
  deriv := by
    intro r
    let x : Phase n M := (0,Pi.single (heatSite o) 1)
    let y := fun u => hartreeState U U⁻¹ u x
    have d : HasDerivAt (fun u => (y u).1) (y (t-r)).2 (t-r) :=
      (ContinuousLinearMap.fst ℝ (Field n M) (Field n M)).hasFDerivAt.comp_hasDerivAt _
        (physical_hartree_state_derivative hν hg he hs x (t-r))
    exact (hasDerivAt_pi.mp d i).comp_const_sub t r
  cont := (pp_continuous U i (heatSite o)).comp (continuous_const.sub continuous_id)

def drivenPort (V : Matrix I I ℝ) (i : I) (o : BathPort M) (t : ℝ) :=
  pathPort o (fun r => ppLeg V (t-r) i (heatSite o)) t

def drivenPosition (V : Matrix I I ℝ) (i : I) (t : ℝ) (w : BathSample M) :=
  Real.sqrt 2 * ∑ o : BathPort M, drivenPort V i o t w

theorem driven_port_continuous (V : Matrix I I ℝ) (i : I) (o : BathPort M) (w : BathSample M) :
    Continuous (fun t => drivenPort V i o t w) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun t r => ppLeg V (t-r) i (heatSite o)*portValue o r w)
    (((pp_continuous V i (heatSite o)).comp (continuous_fst.sub continuous_snd)).mul
      ((port_value_continuous o w).comp continuous_snd)) continuous_id

theorem driven_measurable (V : Matrix I I ℝ) (i : I) :
    Measurable (Function.uncurry (drivenPosition V i)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro w
    exact continuous_const.mul (continuous_finset_sum _ fun o _ => driven_port_continuous V i o w)
  intro t
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun o _ =>
    path_port_measurable o ((pp_continuous V i (heatSite o)).comp
      (continuous_const.sub continuous_id)) t)

theorem driven_port_mem (V : Matrix I I ℝ) (i : I) (o : BathPort M) {t : ℝ} (a : 0≤t) :
    MemLp (drivenPort V i o t) 2 (bathLaw M) :=
  path_port_mem o ((pp_continuous V i (heatSite o)).comp
    (continuous_const.sub continuous_id)) a

theorem driven_port_pair (i j : I) (o p : BathPort M) {s t : ℝ} (a : 0≤s) (b : 0≤t) :
    (∫ w, drivenPort U i o s w * drivenPort U j p t w ∂bathLaw M)=
      if o=p then ∫ r in Ioc 0 (min s t),
        qpLeg U (s-r) i (heatSite o)*qpLeg U (t-r) j (heatSite p) else 0 :=
  path_port_pair o p (positionResponse hν hg he hs i o s)
    (positionResponse hν hg he hs j p t) a b


end
end SlabHeat3D
