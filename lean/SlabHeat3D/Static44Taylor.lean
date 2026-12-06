import SlabHeat3D.Static44Insertion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs

def staticCost44 (ν : ℝ) :=
  |(summedRankBase ν 1 (max (forceLabelCost ν) (1+6*(1/ν^2)))*(4:ℝ)^13)^4|

def forceMoment44 (c : Field n M) (ν ε : ℝ) (i j : S) :=
  ∫ x,centeredCubic c i x*x.1 j ∂gibbs n M ν 1 ε

/-- R11 (95). Sum the two insertions and the free endpoint before Taylor
integration. Pinning either label gives both Schur bounds, uniformly in the slab. -/
theorem static44_taylor (b : Bool) (i : S) :
    let loc := fun (j : S) (a : Bool) => if a=b then i else j
    (∑ j : S,|forceMoment44 C ν ε (loc j true) (loc j false)+
      ε*(6*(cubeGreen44 K⁻¹*K⁻¹) (loc j true) (loc j false))|)≤ε^2*staticCost44 ν := by
  intro loc
  let f := fun j => forcePath44 ν ε C (loc j)
  let T := Icc (0:ℝ) 1
  have k (t) (ht : t ∈ T) : (∑ j,|iteratedDerivWithin 2 (f j) T t|)≤ε^2*staticCost44 ν := by
    let u : Unit ↪ Bool := ⟨fun _ => !b,fun _ _ _ => Subsingleton.elim _ _⟩
    have l : (univ : Finset Bool).erase b=univ.map u := by
      ext a
      cases b <;> cases a <;> simp [u]
    have h := static_pinned_variations hν zero_le_one he hs ht
      (by unfold forceLabelCost; positivity : 0≤forceLabelCost ν)
      univ b u l (mem_univ _) i (fun z => loc (z ()))
      (fun z => by simp [loc]) (fun z j => by cases j; cases b <;> simp [loc,u])
      (fun z => forceStaticLabels C (loc (z ())))
      (fun z => force_static_test hν he hs (loc (z ()))) (mem_univ (!b)) (by cases b <;> decide)
    rw [←Equiv.sum_comp (Equiv.funUnique Unit S)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg ε))
    simpa only [card_univ,Fintype.card_bool,show 2+2=(4:ℕ) from rfl,Nat.cast_ofNat]
      using h.2.2

  have h := row_taylor f (fun j => derivWithin (f j) T)
    (fun j => iteratedDerivWithin 2 (f j) T)
    (fun j => twice_along_canonical (hartree_cumulant_variations hν zero_le_one he hs univ
      (univ_nonempty (α:=Bool)) (forceStaticLabels C (loc j))
      (fun a => (force_static_test hν he hs (loc j) a).growth)).2.2)
    (mul_nonneg (sq_nonneg ε) (abs_nonneg _)) k
  have a (j) : f j 1-f j 0=forceMoment44 C ν ε (loc j true) (loc j false) := by
    refine (force_static_endpoints hν he hs (loc j)).trans ?_
    rw [forceStaticDifference,force_harmonic_zero hν he hs,sub_zero]
    rfl
  have d (j) : derivWithin (f j) T 0=
      -ε*(6*(cubeGreen44 K⁻¹*K⁻¹) (loc j true) (loc j false)) :=
    static44_slope hν he hs _
  simpa only [a,d,neg_mul,sub_neg_eq_add] using h

theorem static44_operator (hp : 0<ε) :
    ArrayOperatorBound (fun i j => forceMoment44 C ν ε i j/ε+
      6*(cubeGreen44 K⁻¹*K⁻¹) i j) (ε*staticCost44 ν) := by
  have a : ArrayOperatorBound (fun i j => forceMoment44 C ν ε i j+
      ε*(6*(cubeGreen44 K⁻¹*K⁻¹) i j)) (ε^2*staticCost44 ν) := by
    have p : 0≤staticCost44 ν := abs_nonneg _
    apply absolute_rows_operator _ (mul_nonneg (sq_nonneg ε) p)
    · intro i
      simpa using static44_taylor hν he hs true i
    · intro j
      simpa using static44_taylor hν he hs false j
  rw [sq,mul_assoc] at a
  simpa only [add_div,mul_div_cancel_left₀ _ hp.ne'] using array_bound_div hp a

theorem r11_95 (hp : 0<ε) :
    ‖energyOp (fun i j => ((forceMoment44 C ν ε i j/ε+
      6*(cubeGreen44 K⁻¹*K⁻¹) i j:ℝ):ℂ))‖≤ε*staticCost44 ν := by
  have p : 0≤ε*staticCost44 ν := mul_nonneg he (abs_nonneg _)
  exact energy_op_bound _ p (fun z => coeff_of_square p
    (array_bound_complex (static44_operator hν he hs hp) z))

end
end SlabHeat3D.EulerSum
