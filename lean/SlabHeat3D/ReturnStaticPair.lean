import SlabHeat3D.ForceStaticLabels
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "G" => gibbs n M ν 1 ε
open ProbabilityTheory

def returnCentered (ν ε : ℝ) (i : I) (x : Ph) :=
  x.1 i^2-(∫ y : Ph,y.1 i^2 ∂gibbs n M ν 1 ε)

theorem return_centered_growth (ν ε : ℝ) (i : I) : TG (returnCentered ν ε i) :=
  ((phase_position_temperate i).pow 2).sub (Function.HasTemperateGrowth.const _)

include hν he in
theorem return_square_pair (i j : I) :
    jointCumulant G (fun b : Bool => fun x : Ph => x.1 (if b then j else i)^2) univ=
      ∫ x,returnCentered ν ε i x*returnCentered ν ε j x ∂G := by
  letI := gibbs_probability (n:=n) (M:=M) hν unitSpring he
  let f := fun b : Bool => fun x : Ph => x.1 (if b then j else i)^2
  let L := labelMoment G f
  have h : L ∅=1 := by simp [L,labelMoment]
  have a := congrFun (reciprocal_moment_identity L h) ∅
  have r : reciprocalMoment L ∅=1 := by simpa [subsetProduct,emptyCoefficient,h] using a
  have u := congrFun (reciprocal_moment_identity L h) {true}
  rw [subsetProduct,show ({true} : Finset Bool).powerset={∅,{true}} by decide] at u
  simp [emptyCoefficient,h,r] at u
  have v : reciprocalMoment L {true}= -L {true} := by linarith
  change partitionCumulant L univ=_
  rw [show (univ : Finset Bool)=insert false {true} by decide,
    inserted_label_cumulant _ (by simp),subsetProduct,
    show ({true} : Finset Bool).powerset={∅,{true}} by decide]
  let X := fun k (x : Ph) => x.1 k^2
  let m := fun k => ∫ x,X k x ∂G
  have p (k) : TG (X k) := (phase_position_temperate k).pow 2
  have h₁ : Integrable (fun x => X i x*X j x) G :=
    (physical_temperate_integrable hν unitSpring he ((p i).mul (p j))).1
  have h₂ : Integrable (fun x => X i x*m j) G :=
    (physical_temperate_integrable hν unitSpring he (p i)).1.mul_const _
  have h₃ : Integrable (fun x => m i*X j x) G :=
    (physical_temperate_integrable hν unitSpring he (p j)).1.const_mul _
  have k (x) : returnCentered ν ε i x*returnCentered ν ε j x=
      (X i x*X j x-X i x*m j)-(m i*X j x-m i*m j) := by
    change (X i x-m i)*(X j x-m j)=_
    ring
  simp_rw [k]
  have b₁ : Integrable (fun x => X i x*X j x-X i x*m j) G := h₁.sub h₂
  have b₂ : Integrable (fun x => m i*X j x-m i*m j) G := h₃.sub (integrable_const _)
  rw [integral_sub b₁ b₂,integral_sub h₁ h₂,
    integral_sub h₃ (integrable_const _),integral_mul_const,integral_const_mul,integral_const,
    probReal_univ,one_smul]
  simp only [sum_insert (by decide : (∅ : Finset Bool) ∉ ({ {true} } : Finset (Finset Bool))),
    sum_singleton,sdiff_empty,sdiff_self,v]
  simp [r]
  simp [L,labelMoment,f,X,m]
  ring

def returnStaticCost (ν : ℝ) := (summedRankBase ν 1 4*(2:ℝ)^13)^2

include hν he hs in
theorem return_square_row (i : I) :
    (∑ j,|∫ x,returnCentered ν ε i x*returnCentered ν ε j x ∂G|)≤returnStaticCost ν := by
  let u : Unit ↪ Bool := ⟨fun _ => true,fun _ _ _ => Subsingleton.elim _ _⟩
  let loc := fun (z : Unit → I) (b : Bool) => if b then z () else i
  have l : (univ : Finset Bool).erase false=univ.map u := by ext b; cases b <;> simp [u]
  have a (j : I) : SiteTest j 4 (fun x => x.1 j^2) := by
    simpa using site_monomial_test j 2 0 (by decide) 1
  have k := (static_pinned_variations hν unitSpring he hs (h:=1) (by simp)
    (by norm_num : (0:ℝ)≤4) univ false u l (mem_univ _) i loc
    (fun _ => rfl) (fun _ _ => rfl) (fun z b x => x.1 (loc z b)^2)
    (fun z b => a _) (mem_univ true) (by decide)).1
  simp only [static_law_actual,loc,return_square_pair hν he,card_univ,Fintype.card_bool,
    Nat.cast_ofNat] at k
  rw [←Equiv.sum_comp (Equiv.funUnique Unit I)]
  exact k

end
end SlabHeat3D
