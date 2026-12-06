import SlabHeat3D.Variance44Subsets
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

local notation "Ph" => Phase n M

section
variable (μ : Measure (Phase n M)) [IsProbabilityMeasure μ]
    (hsign : MeasurePreserving (fun x : Phase n M => -x) μ μ)
include hsign

omit [IsProbabilityMeasure μ] in
theorem variance44_odd {k : ℕ} (u : Fin k → J) (b : Finset (Fin k)) (h : Odd b.card) :
    labelMoment μ (fun i x => energyLeg 1 (u i) x) b=0 := by
  let F := fun i => energyLeg 1 (u i)
  have q := hsign.hasLaw.integral_comp (linear_label_growth F b).1.continuous.aestronglyMeasurable
  have e (x : Ph) : (∏ i ∈ b,F i (-x))=(-1:ℝ)^b.card*∏ i ∈ b,F i x := by
    simp only [map_neg,←neg_one_mul (F _ x),prod_mul_distrib,prod_const]
  change (∫ x,∏ i ∈ b,F i (-x) ∂μ)=∫ x,∏ i ∈ b,F i x ∂μ at q
  simp_rw [e,integral_const_mul,h.neg_one_pow] at q
  change (∫ x,∏ i ∈ b,F i x ∂μ)=0
  linarith

theorem variance44_pair (i j : J) (x y : Ph) :
    rawAppell μ ![i,j] x-rawAppell μ ![i,j] y=
      energyLeg 1 i x*energyLeg 1 j x-energyLeg 1 i y*energyLeg 1 j y := by
  have e := variance44_two μ _ (variance44_odd μ hsign ![i,j]) x y 0 1 (by decide)
  rw [show ({0,1} : Finset (Fin 2))=Finset.univ by decide] at e
  exact e

/-- Compare two evaluations to discard the constant that disappears
under centering. The labels remain distinct even at coincident sites. -/
theorem variance44_four (u : Fin 4 → J) (x y : Ph) :
    let b := fun i j => ∫ z,energyLeg 1 (u i) z*energyLeg 1 (u j) z ∂μ
    let q := fun i j => energyLeg 1 (u i) x*energyLeg 1 (u j) x-
      energyLeg 1 (u i) y*energyLeg 1 (u j) y
    rawAppell μ u x-rawAppell μ u y+
      b 0 1*q 2 3+
      b 0 2*q 1 3+
      b 0 3*q 1 2+
      b 1 2*q 0 3+
      b 1 3*q 0 2+
      b 2 3*q 0 1=
      labelProduct (fun i z => energyLeg 1 (u i) z) x Finset.univ-
      labelProduct (fun i z => energyLeg 1 (u i) z) y Finset.univ := by
  intro b q
  let F := fun i z => energyLeg 1 (u i) z
  have odd : ∀ t : Finset (Fin 4), Odd t.card → labelMoment μ F t=0 := variance44_odd μ hsign u
  have t := variance44_difference μ F x y Finset.univ
  rw [variance44_subsets _ _ (by simp [labelMoment]) odd (variance44_empty μ F x y)] at t
  have m (i j : Fin 4) (h : i≠j) : labelMoment μ F {i,j}=b i j := by
    simp [labelMoment,h,b,F]
  rw [m 0 1 (by decide),variance44_two μ F odd x y 0 1 (by decide),
    m 0 2 (by decide),variance44_two μ F odd x y 0 2 (by decide),
    m 0 3 (by decide),variance44_two μ F odd x y 0 3 (by decide),
    m 1 2 (by decide),variance44_two μ F odd x y 1 2 (by decide),
    m 1 3 (by decide),variance44_two μ F odd x y 1 3 (by decide),
    m 2 3 (by decide),variance44_two μ F odd x y 2 3 (by decide)] at t
  exact t

end

def pairRead44 (ρ : Measure Ph) (i j : J) (x y : Ph) :=
  ((rawAppell ρ ![i,j] x-rawAppell ρ ![i,j] y:ℝ):ℂ)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

theorem variance44_internal (u : Fin 4 → J) (x y : Ph) :
    let D := delta44 U ν ε
    (rawAppell H u x:ℂ)-rawAppell H u y=
      (rawAppell G u x:ℂ)-rawAppell G u y+
      D (u 0) (u 1)*pairRead44 G (u 2) (u 3) x y+
      D (u 0) (u 2)*pairRead44 G (u 1) (u 3) x y+
      D (u 0) (u 3)*pairRead44 G (u 1) (u 2) x y+
      D (u 1) (u 2)*pairRead44 G (u 0) (u 3) x y+
      D (u 1) (u 3)*pairRead44 G (u 0) (u 2) x y+
      D (u 2) (u 3)*pairRead44 G (u 0) (u 1) x y := by
  intro D
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  letI := harmonic_probability (n:=n) (M:=M) p zero_le_one a s
  have q := physical_gibbs_global_sign (n:=n) (M:=M) ν 1 ε
  have h := (variance44_four G q u x y).trans
    (variance44_four H (return_reference_sign p a s) u x y).symm
  unfold D delta44 pairRead44
  simp_rw [variance44_pair G q]
  norm_cast
  linarith only [h]

end
end SlabHeat3D.EulerSum
