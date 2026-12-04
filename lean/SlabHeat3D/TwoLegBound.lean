import SlabHeat3D.TwoLegContraction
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

local notation "W" => Set.Icc (0:ℝ) 1
local notation "μ" => staticLaw ν g ε v
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

local notation "A" => leftLabels (Fin k) (Fin k)
local notation "Q" => topColumns J k
local notation "Pairs" => Finset.powersetCard 2 (univ : Finset (Fin k))

theorem inverse_chart_bound : ArrayOperatorBound (chartEntry U⁻¹) (1+1/ν) := by
  intro y
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (f:=fun j => y j^2),mul_add]
  simp_rw [chart_entry_left,chart_entry_right]
  have p : 0≤1/ν := by positivity
  have e : 1/ν^2≤(1+1/ν)^2 := by rw [←one_pow 2,←div_pow]; nlinarith
  exact add_le_add ((physical_energy_inverse_root_bound hν hg he hs (fun i => y (.inl i))).trans
    (mul_le_mul_of_nonneg_right e (sum_nonneg (fun _ _ => sq_nonneg _))))
    (le_mul_of_one_le_left (by positivity) (by nlinarith))

def doubleSite (n M : ℕ) : Site n M ↪ (Fin 2 → SlabCoord (Site n M)) :=
  ⟨fun i _ => Sum.inl i,fun _ _ h => Sum.inl.inj (congrFun h 0)⟩

theorem inverse_tensor_symmetric (a b : Fin 2 → J) :
    tensorEntry (chartEntry U⁻¹) a b=tensorEntry (chartEntry U⁻¹) b a := by
  apply prod_congr rfl
  intro j _
  cases a j <;> cases b j
  · rename_i i l
    exact congrArg (fun B : Matrix I I ℝ => B l i) (physical_energy_root_inverse hν hg he hs).2.2
  · rfl
  · rfl
  · simp [chartEntry,eq_comm]

/-- R20 before (174). Restrict the tensor square to its repeated
position rows, then apply the transpose. Neither step costs volume. -/
theorem repeated_rows_bound (z : (Fin 2 → J) → ℂ) :
    let mat := tensorEntry (k:=2) (chartEntry U⁻¹)
    let e := doubleSite n M
    (∑ a,‖∑ b,((∑ i,mat (e i) a*mat (e i) b:ℝ):ℂ)*z b‖^2)≤
      ((1+1/ν)^4)^2*∑ b,‖z b‖^2 := by
  intro mat e
  let w := fun i => ∑ b,(mat (e i) b:ℂ)*z b
  let r := Function.Embedding.refl (Fin 2 → J)
  have h := tensor_array_bound _ (inverse_chart_bound (n:=n) (M:=M) hν hg he hs) 2
  have u := gram_restrict_bound _ h e r z
  have t := gram_restrict_bound _ h r e w
  have eq (a : Fin 2 → J) :
      (∑ b,((∑ i,mat (e i) a*mat (e i) b:ℝ):ℂ)*z b)=∑ i,(mat a (e i):ℂ)*w i := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc,w,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [show mat (e i) a=mat a (e i) from inverse_tensor_symmetric hν hg he hs _ _]
  simp_rw [eq]
  refine (t.trans (mul_le_mul_of_nonneg_left u (sq_nonneg _))).trans_eq ?_
  rw [←mul_assoc]
  ring

theorem two_leg_bound (s : LegPair k) (K : (Fin k → J) → ℂ) :
    (∑ a,‖twoLegAction U⁻¹ s K a‖^2)≤((1+1/ν)^4)^2*∑ a,‖K a‖^2 := by
  rw [sum_fill_legs s,sum_fill_legs s (fun a => ‖K a‖^2),sum_comm,
    sum_comm (f:=fun b d => ‖K (fillLegs s b d)‖^2),mul_sum]
  apply sum_le_sum
  intro d _
  have t := repeated_rows_bound hν hg he hs (fun b => K (fillLegs s b d))
  simp only [tensorEntry,Fin.prod_univ_two,doubleSite,Function.Embedding.coeFn_mk] at t
  simp only [twoLegAction,twoLegKernel,fill_chosen,fill_rest]
  exact t

end
end SlabHeat3D
