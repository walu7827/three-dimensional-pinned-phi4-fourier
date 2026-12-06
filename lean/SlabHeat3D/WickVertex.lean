import SlabHeat3D.HarmonicTestStep
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

variable [Fintype α] (F : α → Phase n M →L[ℝ] ℝ)
local notation "Y" => fun i x => F i x
local notation "W" => harmonicTest hν hg he hs F

theorem harmonic_test_linear (l : Ph →L[ℝ] ℝ) :
    W l=connectedLegs (fun j => F j (harmonicVector U l)) 1 := by
  have e := harmonic_test_step hν hg he hs F l (Function.HasTemperateGrowth.const 1)
    (Function.HasTemperateGrowth.const 0) (by simp)
  rw [harmonic_test_unit hν hg he hs F (fun j => F j (harmonicVector U l)),connected_legs_succ] at e
  simpa using e

/-- The four steps are the four legs of the single Wick vertex, with
arbitrarily many external occurrences throughout. -/
theorem harmonic_test_wick_four (l : Ph →L[ℝ] ℝ) (c : ℝ) (hc : l (harmonicVector U l)=c) :
    W (fun x => l x^4-6*c*l x^2+3*c^2)=
      connectedLegs (fun j => F j (harmonicVector U l)) 4 := by
  let w := fun j => F j (harmonicVector U l)
  have t := l.hasTemperateGrowth
  have two : W (fun x => l x^2-c)=connectedLegs w 2 := by
    have e := harmonic_test_step hν hg he hs F l t (Function.HasTemperateGrowth.const c)
      (fun x => by rw [l.fderiv,hc])
    rw [harmonic_test_linear,connected_legs_succ] at e
    simpa only [pow_two] using e
  have three : W (fun x => l x^3-3*c*l x)=connectedLegs w 3 := by
    have e := harmonic_test_step hν hg he hs F l
      (p:=fun x => l x^2-c) (r:=fun x => 2*c*l x)
      ((t.pow 2).sub (.const c)) ((Function.HasTemperateGrowth.const _).mul t) (by
        intro x
        have h := (((l.hasFDerivAt (x:=x)).pow 2).sub_const c)
        rw [h.fderiv]
        simp [hc]
        ring)
    rw [two,connected_legs_succ] at e
    rw [show (fun x => l x^3-3*c*l x)=(fun x => l x*(l x^2-c)-2*c*l x) from
      funext (fun x => by ring)]
    exact e
  have e := harmonic_test_step hν hg he hs F l
    (p:=fun x => l x^3-3*c*l x) (r:=fun x => (3*l x^2-3*c)*c)
    ((t.pow 3).sub ((Function.HasTemperateGrowth.const _).mul t))
    ((((Function.HasTemperateGrowth.const _).mul (t.pow 2)).sub (.const _)).mul (.const _)) (by
      intro x
      have a := l.hasFDerivAt (x:=x)
      have h := (a.pow 3).sub (a.const_mul (3*c))
      have b := congrArg (fun u : Ph →L[ℝ] ℝ => u (harmonicVector U l)) h.fderiv
      refine b.trans ?_
      simp [hc]
      ring)
  rw [three,connected_legs_succ] at e
  rw [show (fun x => l x^4-6*c*l x^2+3*c^2)=
    (fun x => l x*(l x^3-3*c*l x)-(3*l x^2-3*c)*c) from funext (fun x => by ring)]
  exact e

end
end SlabHeat3D
