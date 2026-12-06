import SlabHeat3D.Parts152Energy
import SlabHeat3D.Parts152Bounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

def budget152 (ν d e L T : ℝ) :=
  2*(cost152 ν d*e)+(T-L)*(remCost152 ν d*e^4)

/-- Both endpoint and ordered errors in (152), in operator and volume
normalized Hilbert–Schmidt norms, before taking the mirror odd part. -/
theorem error152_bounds (hp : 0<ε) {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (v w y z : Fin 4) (ξ : ℝ) :
    let E := error152 U K Δ ε A v w y z L T ξ
    PairBound E (budget152 ν d ε L T) ∧
    size44 E≤Real.sqrt 2*budget152 ν d ε L T := by
  intro E
  have b : PairBound E (budget152 ν d ε L T) :=
    return_pair_add (q152_bounds p a s hp k h l u v w y z ξ).2
      (ordered152_bound p a s hp k h l u v w y z ξ)
  have x := cost152_nonneg ν d
  have r := sub_nonneg.mpr u
  exact ⟨b,short_pair_size (by unfold budget152 remCost152; positivity) b⟩

theorem size152_add (X Y : Mat) : size44 (X+Y)≤size44 X+size44 Y := by
  unfold size44
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (row_hs_add X Y) (by positivity)

/-- Only the endpoint and frequency terms enter this estimate. The
ordered errors never enter the derivative in (151). -/
theorem generator152_bound (hp : 0<ε) {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (v w y z : Fin 4) (ξ : ℝ) :
    size44 (generator152 U (q152 U K Δ ε A v w y z L T ξ))≤
      size44 (main151 U K Δ ε A v w y z L T ξ)+
        Real.sqrt 2*((|ξ| *(T-L)+2)*(cost152 ν d*ε)) := by
  let Q := q152 U K Δ ε A v w y z L T ξ
  let E := ends152 U K Δ ε A v w y z L T ξ
  let F := Matrix.of (main151 U K Δ ε A v w y z L T ξ)
  let c := (ξ:ℂ)*Complex.I
  have eq : generator152 U Q=F+((-c) • Q+(-1:ℂ) • E) := by
    have r : F=generator152 U Q+c • Q+E := parts152 p a s A v w y z u ξ
    rw [r,neg_smul,neg_one_smul]
    abel
  obtain ⟨b,g⟩ := q152_bounds p a s hp k h l u v w y z ξ
  have t := return_pair_add (input_pair_scale b (-c)) (input_pair_scale g (-1))
  rw [norm_neg,show ‖c‖=|ξ| by simp [c],norm_neg,norm_one,one_mul,
    ←mul_assoc,←add_mul] at t
  have x := cost152_nonneg ν d
  have r := sub_nonneg.mpr u
  rw [eq]
  exact (size152_add _ _).trans (add_le_add le_rfl (short_pair_size (by positivity) t))

end
end SlabHeat3D.EulerSum
