import SlabHeat3D.Slice194Bounds
import SlabHeat3D.Slice194Entry
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {L : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "O" => physicalGrade p zero_le_one a U
local notation "Ph" => Phase n M
local notation "D" => (L+1+1:ℕ)
local notation "Z" => ComplexSlots (SlabCoord (Site n M)) (L+1+1)
local notation "Sm" => ε*Real.exp (2*gradeExponent ν 1*((((L+1+1):ℕ):ℝ)+1)^4)≤1/10
local notation "F" => driftCost ν 1
open Fin.CommRing
local notation "Main" => fun (K : ComplexSlots (SlabCoord (Site n M)) (L+1+1)) i => energyAppellTensor U γ (headSlices K i)
local notation "Bnd" => lowBounds194 p a s
local notation "Pair" => slicePair U γ

theorem low_pair194 {u v : J → Ph → ℂ} (hu : ∀ i,u i ∈ phasePolys n M L)
    (hv : ∀ i,v i ∈ phasePolys n M L) {r t : ℝ} (rp : 0≤r) (tp : 0≤t)
    (bu : (∑ i,∫ x,‖u i x‖^2 ∂γ)≤r^2) (bv : (∑ i,∫ x,‖v i x‖^2 ∂γ)≤t^2) :
    ‖Pair u v‖≤F*(r*t) := by
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  have sq (f : Ph → ℂ) (h : f ∈ phasePolys n M L) : Integrable (fun x => ‖f x‖^2) γ :=
    (complex_square_real (tempered_pair_integrable p zero_le_one a
      (phase_polys_growth h) (phase_polys_growth h))).1
  refine (integrated_array_bound fp (energy_drift_bound p zero_le_one a s) u v
    (fun i => sq _ (hu i)) (fun i => sq _ (hv i)) (fun i j =>
      tempered_pair_integrable p zero_le_one a (phase_polys_growth (hu i))
        (phase_polys_growth (hv j)))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    ((Real.sqrt_le_sqrt bu).trans_eq (Real.sqrt_sq rp))
    ((Real.sqrt_le_sqrt bv).trans_eq (Real.sqrt_sq tp)) (Real.sqrt_nonneg _) rp) fp

theorem cross_bound194 (sm : Sm) {H K : Z}
    (hh : ∀ σ t,H (slotPerm σ t)=H t) (hk : ∀ σ t,K (slotPerm σ t)=K t)
    {r : ℝ} (rp : 0≤r) (low : Bnd K r) :
    ‖(∫ x,conj (O H x)*equilibriumAction ν 1 ε (O K) x ∂γ)-
      (D:ℂ)^2*Pair (Main H) (Main K)‖≤
      (1+2*(D:ℝ))*F*(testCost194 ν L*ε*cLength H*r) := by
  have b := general_bounds194 p a s sm hh
  have tp : 0≤testCost194 ν L*ε*cLength H :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) a) (coeff_nonneg _)
  have u := derivative_poly194 p a s sm hh
  have v := derivative_poly194 p a s sm hk
  have y := low_poly194 p a s H
  have z := low_poly194 p a s K
  rw [cross_identity194 p a s sm hh hk]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have dp : 0≤(D:ℝ) := by positivity
  exact (add_le_add (add_le_add (low_pair194 p a s u v tp rp b.2 low.2)
    (mul_le_mul_of_nonneg_left (low_pair194 p a s u z tp rp b.2 low.1) dp))
    (mul_le_mul_of_nonneg_left (low_pair194 p a s y v tp rp b.1 low.2) dp)).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
