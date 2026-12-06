import SlabHeat3D.PolynomialLayers
import SlabHeat3D.TransitTrial
import SlabHeat3D.QuarticHessian

namespace SlabHeat3D
open Function MeasureTheory
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

theorem phase_position_polynomial (i : Site n M) : Pol 1 (fun x => x.1 i) :=
  ParityPolynomial.linear ((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.fst ℝ (Field n M) (Field n M)))

theorem phase_momentum_polynomial (i : Site n M) : Pol 1 (fun x => x.2 i) :=
  ParityPolynomial.linear ((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M)))

private theorem polysum {ι : Type*} [Fintype ι] {d : ℕ} {f : ι → Ph → ℝ} (h : ∀ i,Pol d (f i)) :
    Pol d (fun x => ∑ i,f i x) := ParityPolynomial.finset_sum Finset.univ (fun i _ => h i)

theorem physical_energy_polynomial (ν g ε : ℝ) : Pol 4 (energy ν g ε) := by
  have bond (i j : Site n M) : Pol 2 (fun x => (x.1 i-x.1 j)^2) :=
    ((phase_position_polynomial i).sub (phase_position_polynomial j)).pow 2
  have de := polysum (fun j : Fin n => polysum (fun a : Face M => bond (j.succ,a) (j.castSucc,a)))
  have tr := polysum (fun i : Site n M => (bond (i.1,shiftY i.2) i).add (bond (i.1,shiftZ i.2) i))
  have ke := polysum (fun i : Site n M => ((phase_momentum_polynomial i).pow 2).scale (2:ℝ)⁻¹)
  have site := polysum (fun i : Site n M =>
    ((((phase_position_polynomial i).pow 2).scale (ν^2/2)).pad).add (((phase_position_polynomial i).pow 4).scale (ε/4)))
  change Pol 4 (fun x => energy ν g ε x)
  simpa only [energy,hamiltonian,potential,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
    ke.pad.add (site.add (((de.add tr).scale (g/2)).pad))

theorem transit_source_polynomial : Pol 2 transitSource := by
  have term (i : Site n M) : Pol 2 (fun x => x.2 i^2-1) := ((phase_momentum_polynomial i).pow 2).sub
    ((ParityPolynomial.const (E:=Ph) 1).pad)
  have h := ((polysum (fun a => term (left a))).sub (polysum (fun a => term (right a)))).scale
    (Real.sqrt ((n:ℝ)/area M)/2)
  change Pol 2 (fun x => transitSource x)
  simpa only [transitSource,sigma,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h

theorem physical_force_polynomial (ν g ε : ℝ) (s : Site n M) : Pol 3 (positionD s (energy ν g ε)) :=
  (physical_energy_polynomial (n:=n) (M:=M) ν g ε).derivative (Pi.single s 1,0)

private theorem linear_drift {d f} (h : Pol d f) {l} (hl : Pol 1 l) (v : Ph) :
    Pol d (fun x => l x*ParityPolynomial.directional v f x) := by
  cases d with
  | zero => rw [h.derivative_zero]; simpa using ParityPolynomial.zero (E:=Ph) 0
  | succ d => simpa only [Nat.add_comm 1 d] using hl.mul (h.derivative v)

private theorem cubic_drift {d f} (h : Pol d f) {l} (hl : Pol 3 l) (v : Ph) :
    Pol (d+2) (fun x => l x*ParityPolynomial.directional v f x) := by
  cases d with
  | zero => rw [h.derivative_zero]; simpa using ParityPolynomial.zero (E:=Ph) 2
  | succ d => simpa only [show 3+d=d+1+2 by omega] using hl.mul (h.derivative v)

private theorem second_diffusion {d f} (h : Pol d f) (v : Ph) :
    Pol d (ParityPolynomial.directional v (ParityPolynomial.directional v f)) := by
  cases d with
  | zero => rw [h.derivative_zero]; exact (ParityPolynomial.zero (E:=Ph) 1).derivative v
  | succ d => cases d with
    | zero => rw [(h.derivative v).derivative_zero]; exact ParityPolynomial.zero _
    | succ k => exact ((h.derivative v).derivative v).pad

theorem physical_reservoir_degree {d f} (h : Pol d f) (T : ℝ) (i : Site n M) : Pol d (reservoir T i f) := by
  exact ((second_diffusion h (momentumDirection i)).scale T).sub
    (linear_drift h (phase_momentum_polynomial i) (momentumDirection i))

theorem physical_generator_degree (ν g ε bias : ℝ) {d f} (h : Pol d f) :
    Pol (d+2) (generator ν g ε bias f) := by
  have hA (i : Site n M) := ((linear_drift h (phase_momentum_polynomial i) (Pi.single i 1,0)).pad).sub
    (cubic_drift h (physical_force_polynomial ν g ε i) (momentumDirection i))
  exact ((polysum hA).add ((polysum (fun a => physical_reservoir_degree h (1+bias/2) (left a))).pad)).add
    ((polysum (fun a => physical_reservoir_degree h (1-bias/2) (right a))).pad)

/-- The pinning cubic is the entire change from the harmonic force.
The spring matrix, including the actual ends, is kept unchanged. -/
theorem physical_quartic_force_difference (ν g ε : ℝ) (i : Site n M) (x : Ph) :
    positionD i (energy ν g ε) x=positionD i (energy ν g 0) x+ε*(x.1 i)^3 := by
  have H (e : ℝ) := congrArg (fun v : Ph => v.2 i) (physical_drift_split ν g e x)
  have eq (e : ℝ) : -positionD i (energy ν g e) x-friction i*x.2 i=
      (harmonicSlabDrift ν g x).2 i-e*(x.1 i)^3 := H e
  linarith only [eq ε,eq 0]

theorem physical_harmonic_generator_degree (ν g bias : ℝ) {d f} (h : Pol d f) :
    Pol d (generator ν g 0 bias f) := by
  have hF (i : Site n M) : Pol 1 (positionD i (energy ν g 0)) := by
    let l := ((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).comp
      (harmonicSlabDrift (n:=n) (M:=M) ν g)
    have eq : positionD i (energy ν g 0)=fun x => (-1:ℝ)*l x-friction i*x.2 i := by
      funext x
      have H := congrArg (fun v : Ph => v.2 i) (physical_drift_split ν g 0 x)
      change -positionD i (energy ν g 0) x-friction i*x.2 i=l x-0*(x.1 i)^3 at H
      linarith only [H]
    rw [eq]; exact ((ParityPolynomial.linear l).scale (-1)).sub ((phase_momentum_polynomial i).scale _)
  have hA (i : Site n M) := (linear_drift h (phase_momentum_polynomial i) (Pi.single i 1,0)).sub
    (linear_drift h (hF i) (momentumDirection i))
  exact ((polysum hA).add (polysum (fun a => physical_reservoir_degree h (1+bias/2) (left a)))).add
    (polysum (fun a => physical_reservoir_degree h (1-bias/2) (right a)))

/-- The polynomial multiplying ε in the ascent to the next even grade. -/
def quarticAscent (f : Ph → ℝ) (x : Ph) := ∑ i,(x.1 i)^3*momentumD i f x

theorem physical_quartic_ascent_degree {d f} (h : Pol d f) : Pol (d+2) (quarticAscent f) :=
  polysum (fun i => cubic_drift h ((phase_position_polynomial i).pow 3) (momentumDirection i))

theorem physical_generator_quartic_split (ν g ε bias : ℝ) (f : Ph → ℝ) (x : Ph) :
    generator ν g ε bias f x=generator ν g 0 bias f x-ε*quarticAscent f x := by
  have e (i : Site n M) :
      x.2 i*positionD i f x-positionD i (energy ν g ε) x*momentumD i f x=
      (x.2 i*positionD i f x-positionD i (energy ν g 0) x*momentumD i f x)-ε*((x.1 i)^3*momentumD i f x) := by
    rw [physical_quartic_force_difference]; ring
  unfold generator hamiltonDrift quarticAscent
  change (∑ i,(x.2 i*positionD i f x-positionD i (energy ν g ε) x*momentumD i f x))+_+_=_-_
  simp_rw [e]; rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  let a := ∑ i : Site n M,(x.2 i*positionD i f x-positionD i (energy ν g 0) x*momentumD i f x)
  let b := ε*∑ i : Site n M,(x.1 i)^3*momentumD i f x
  let c := ∑ i : Face M,reservoir (1+bias/2) (left i) f x
  let d := ∑ i : Face M,reservoir (1-bias/2) (right i) f x
  change (a-b)+c+d=(a+c+d)-b; ring

end
end SlabHeat3D
