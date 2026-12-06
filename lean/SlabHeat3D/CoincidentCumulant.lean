import SlabHeat3D.CoincidentWard
import SlabHeat3D.CoincidentLabels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "C" => hartreeProfile n M p zero_le_one a s
local notation "Ph" => Phase n M
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "B" => sym149 K Δ ε
local notation "R" => rem149 Δ

theorem mixed149 (l j : S) : (∫ x : Ph,x.1 l*x.2 j ∂gibbs n M ν 1 ε)=0 := by
  let f := fun x : Ph => x.1 l*x.2 j
  have m : Function.HasTemperateGrowth f := (phase_position_temperate l).mul (phase_momentum_temperate j)
  have r := momentumReverse_gibbs (n:=n) (M:=M) ν 1 ε
  have h : (∫ x,f (momentumReverse x) ∂gibbs n M ν 1 ε)=∫ x,f x ∂gibbs n M ν 1 ε := by
    rw [←integral_map r.aemeasurable m.1.continuous.measurable.aestronglyMeasurable,r.map_eq]
  simp only [f,momentumReverse,Pi.neg_apply,mul_neg,integral_neg] at h
  linarith

theorem moment149 (l j : S) :
    (∫ x : Ph,x.1 l*x.1 j ∂G)=K⁻¹ l j+Δ l j := by
  rw [gap149,of_apply,green149 p a s]
  simp [siteMoment,siteField,energyChart]

theorem triple149_position (hp : 0<ε) (l j : S) :
    (∫ x : Ph,x.1 l^3*x.1 j ∂G)-3*(∫ x : Ph,x.1 l*x.1 l ∂G)*(∫ x : Ph,x.1 l*x.1 j ∂G)=
      (B*K⁻¹+R) l j := by
  have int (f : Ph → ℝ) (h : Function.HasTemperateGrowth f) :=
    (physical_temperate_integrable p zero_le_one a h).1
  have q := phase_position_temperate (n:=n) (M:=M) l
  have v := phase_position_temperate (n:=n) (M:=M) j
  have w := congrArg (fun T : Root => T l j) (ward149 p a s hp)
  change forceMoment44 C ν ε l j=((-ε⁻¹) • (K*Δ)) l j at w
  have c : C l=K⁻¹ l l := (physical_hartree_self_consistent p zero_le_one a s).2.1 l
  rw [←split149,Matrix.sub_apply,←w,smul_apply,smul_eq_mul,diagonal_mul,diag_apply,Matrix.add_apply,
    forceMoment44]
  simp only [centeredCubic,sub_mul,mul_assoc (3*C l)]
  have u : Integrable (fun x : Ph => x.1 l^3*x.1 j) G := int _ ((q.pow 3).mul v)
  have z : Integrable (fun x : Ph => x.1 l*x.1 j) G := int _ (q.mul v)
  rw [integral_sub u (z.const_mul _),
    integral_const_mul,moment149 p a s,moment149 p a s,c]
  ring

def block149 (L X : Root) (e : ℝ) (l : S) : J → ℝ :=
  Sum.elim ((sym149 L X e*L⁻¹+rem149 X) l) 0

/-- R17 (149) on a labelled internal block of (148), in physical
coordinates. The fourth leg may also read a momentum. -/
theorem r17_149_cumulant (hp : 0<ε) {α : Type*} [DecidableEq α]
    {b : Finset α} (four : b.card=4) {r : α} (hr : r ∈ b)
    (F : α → Ph →L[ℝ] ℝ) (l : S) (d : J)
    (same : ∀ i ∈ b,i≠r → ∀ x,F i x=x.1 l)
    (last : ∀ x,F r x=energyLeg 1 d x) :
    jointCumulant G (fun i x => F i x) b=block149 K Δ ε l d := by
  rw [triple149 p a four hr F l same]
  simp_rw [last]
  cases d with
  | inl j =>
    have h (x : Ph) : energyLeg 1 (.inl j) x=x.1 j := by
      change ((1 : Root) *ᵥ x.1) j = x.1 j
      simp
    simp_rw [h]
    exact triple149_position p a s hp l j
  | inr j =>
    change (∫ x : Ph,x.1 l^3*x.2 j ∂G)-3*_*(∫ x : Ph,x.1 l*x.2 j ∂G)=0
    rw [mixed149,mul_zero,sub_zero]
    simpa [centeredCubic] using force_cubic_momentum_zero (ν:=ν) (ε:=ε) 0 l j

end
end SlabHeat3D.EulerSum
