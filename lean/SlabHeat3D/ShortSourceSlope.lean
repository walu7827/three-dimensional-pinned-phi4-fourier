import SlabHeat3D.FourthReturnBounds
import SlabHeat3D.PolarEndpoint
import SlabHeat3D.SourceFrequencyBrackets
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

variable (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
local notation "Rₛ" => sourceRead (n:=n) (M:=M) ν 1 ε T ξ
local notation "D" => energyDriftMatrix U
local notation "Z" => (fun {d : ℕ} (a : Fin d → J) (x : Ph) => (energyAppell U H a x:ℂ))

/-- R14 (121), the true source paired with the harmonic generator.
Both endpoint terms use the original volume. -/
def sourceSlope (c : Field n M) (ν ε T ξ : ℝ) (f : Ph → ℂ) :=
  (portPhase ξ T*truePair ν 1 ε f T-truePair ν 1 ε f 0)/(slabVolume n M:ℂ)-
    ((ξ:ℂ)*Complex.I)*sourceRead ν 1 ε T ξ f-
    (ε:ℂ)*sourceRead ν 1 ε T ξ (hartreePerturbation c f)

include hν he hn ht in
theorem slope_reads (c : Field n M) :
    ReadsPolys k (sourceSlope c ν ε T ξ) := by
  have a := true_reads (M:=M) (k:=k) hν he hn T
  have b := true_reads (M:=M) (k:=k) hν he hn 0
  have r := oscillatory_reads (M:=M) (k:=k) hν he hn ht ξ
  have q := (oscillatory_reads (M:=M) (k:=k+2) hν he hn ht ξ).force c
  constructor
  · intro f g u v
    unfold sourceSlope
    rw [a.add u v,b.add u v,r.add u v,q.add u v]
    ring
  · intro f u z
    unfold sourceSlope
    rw [a.scale u z,b.scale u z,r.scale u z,q.scale u z]
    ring

include hn ht in
theorem label_source_slope (a : Fin k → J) :
    sourceSlope C₀ ν ε T ξ (Z a)=
      ∑ h,∑ i,(D (a h) i:ℂ)*Rₛ (Z (Function.update a h i)) := by
  have b := source_read_parts hν zero_le_one he hn ξ ht
    (phase_polys_growth (wick_label_poly hν he hs a))
  rw [true_wick_action hν he hs a,←Fintype.sum_prod_type' (f:=fun h i =>
    (D (a h) i:ℂ) • Z (Function.update a h i))] at b
  let f := fun t : Fin k × J => Z (Function.update a t.1 t.2)
  let c := fun t : Fin k × J => (D (a t.1) t.2:ℂ)
  have m (t) : f t ∈ phasePolys n M (k+2) :=
    phase_polys_mono (by omega : k≤k+2) (wick_label_poly hν he hs _)
  have q := hartree_perturbation_degree C₀ (wick_label_poly hν he hs a)
  have r := oscillatory_reads (M:=M) (k:=k+2) hν he hn ht ξ
  rw [r.add (show (∑ t,c t • f t) ∈ phasePolys n M (k+2) from
      Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (m t))) (Submodule.smul_mem _ _ q),
    r.scale q,r.sum _ c m,Fintype.sum_prod_type] at b
  unfold sourceSlope
  dsimp only [c,f] at b
  rw [←b]
  ring

include hn ht in
theorem tensor_source_derivative (K : ComplexSlots J k) {t : ℝ} (h : 0≤t) :
    let f := fun s => harmonicTransition U s (energyAppellTensor U H K)
    HasDerivWithinAt (fun s => Rₛ (f s)) (sourceSlope C₀ ν ε T ξ (f t)) (Ici 0) t := by
  intro f
  have e (s) (p : 0≤s) := wick_read_clock hν he hs (le_refl k)
    (oscillatory_reads hν he hn ht ξ) K p
  have d := HasDerivAt.fun_sum (u:=univ) (fun a _ =>
    (propagate_label_deriv U K a t).mul_const (Rₛ (Z a)))
  refine (d.hasDerivWithinAt.congr e (e t h)).congr_deriv ?_
  unfold f
  rw [wick_read_clock hν he hs (le_refl k) (slope_reads hν he hn ht ξ C₀) K h]
  simp_rw [label_source_slope hν he hs hn ht ξ]
  have w := wick_transpose U (propagateSlots U t K) (fun a => Rₛ (Z a))
  simp only [mul_comm] at w ⊢
  exact w.symm

end
end SlabHeat3D.EulerSum
