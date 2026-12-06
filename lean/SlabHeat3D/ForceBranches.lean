import SlabHeat3D.ForceAtoms
import SlabHeat3D.NormalCubic
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

/-- Of the three new positions, b contract with distinct old labels
and a remain open. Apply all contractions before inserting open legs. -/
def act (W : Root) (i : S) (a b : ℕ) (p : Ph → ℂ) :=
  (wickA W i)^[a] ((wickD (harmonicVector W (siteLeg i)))^[b] p)

theorem act_sum {ι : Type*} [Fintype ι] (W : Root) (i : S) (a b : ℕ)
    (p : ι → Ph → ℂ) (h : ∀ j,TG (p j)) :
    act W i a b (fun x => ∑ j,p j x)=fun x => ∑ j,act W i a b (p j) x := by
  have s (T : (Ph → ℂ) → Ph → ℂ) (g : ∀ f,TG f → TG (T f))
      (d : ∀ q : ι → Ph → ℂ,(∀ j,TG (q j)) →
        T (fun x => ∑ j,q j x)=fun x => ∑ j,T (q j) x)
      (q : ι → Ph → ℂ) (t : ∀ j,TG (q j)) (m : ℕ) :
      (∀ j,TG (T^[m] (q j))) ∧
      T^[m] (fun x => ∑ j,q j x)=fun x => ∑ j,T^[m] (q j) x := by
    induction m with
    | zero => exact ⟨t,rfl⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply',ih.2]
      exact ⟨fun j => g _ (ih.1 j),d _ ih.1⟩
  have t := s _ (fun _ => wickD_growth (harmonicVector W (siteLeg i)))
    (wickD_sum _) p h b
  unfold act
  rw [t.2,(s _ (fun _ => wickA_growth W i) (wickA_sum W i) _ t.1 a).2]

theorem act_zero (W : Root) (i : S) (a b : ℕ) : act W i a b (fun _ => 0)=fun _ => 0 := by
  have d : wickD (harmonicVector W (siteLeg i)) (fun _ => 0)=fun _ => 0 := by
    funext x; simp [wickD]
  have e : wickA W i (fun _ => 0)=fun _ => 0 := by funext x; simp [wickA,d]
  unfold act
  rw [Function.iterate_fixed d,Function.iterate_fixed e]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def branch (W : Root) (Y : WickDiagram n M (Fin k) V E) (v : V) (a b : ℕ) (x : Ph) :=
  ∑ f : V → S,act W (f v) a b (Y.atom W f) x

theorem branch_position (Y : WickDiagram n M (Fin k) V E) (v : V) (a : ℕ) :
    branch U Y v (a+1) 0=branch U (Y.position v) v a 0 := by
  funext x
  simp only [branch,act,Function.iterate_zero_apply,Function.iterate_succ_apply,
    atom_position hν he hs]

theorem branch_link (X : WickDiagram n M (Fin (k+1)) V E) (v : V) (a b : ℕ) :
    branch U X v a (b+1)=fun x => ∑ r,branch U (X.link r v U) v a b x := by
  funext x
  unfold branch
  rw [sum_comm (s:=univ (α:=Fin (k+1)))]
  apply sum_congr rfl
  intro f _
  change act U (f v) a b (wickD _ (X.atom U f)) x=_
  rw [atom_link hν he hs,act_sum _ _ _ _ _ (fun r => atom_growth _ _ _)]

theorem branch_empty (X : WickDiagram n M (Fin 0) V E) (v : V) (a b : ℕ) :
    branch U X v a (b+1)=fun _ => 0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  funext x
  apply sum_eq_zero
  intro f _
  change act U (f v) a b (wickD _ (X.atom U f)) x=_
  rw [WickDiagram.atom,row_direction_empty,act_zero]

end
end SlabHeat3D.EulerSum
