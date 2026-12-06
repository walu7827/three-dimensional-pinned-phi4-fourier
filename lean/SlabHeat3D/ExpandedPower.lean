import SlabHeat3D.FixedGraphSums
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u v w z

variable {ν : ℝ} {Ω : Type z} {s : Ω → Board ν}

theorem WickDiagram.Bounded.enlarge {n M k : ℕ} [NeZero M] {V E : Type*}
    {X : WickDiagram n M (Fin k) V E} {L K : ℝ} (h : X.Bounded L) (e : L≤K) :
    X.Bounded K :=
  ⟨h.one.trans e,fun i j => (h.weight i j).trans e,fun i => (h.matrix i).trans e,
    fun c i => (h.column c i).trans e⟩

theorem term_pair (T R : GraphTerm.{u,v,z} s) :
    ∃ C : ℝ,∀ o,Integrable (T.eval o) (s o).law ∧
      Integrable (fun x => conj (T.eval o x)*R.eval o x) (s o).law ∧
      ‖centeredPair (s o).law (T.eval o) (R.eval o) /
        (slabVolume (s o).n (s o).M:ℂ)‖≤C := by
  let L := max T.bound R.bound
  refine ⟨covarianceBound T.shape R.shape ν L,?_⟩
  intro o
  have t := tensor_partitions (s o).pos zero_le_one (s o).nonneg (s o).small 1
    (T.input o).tensor (R.input o).tensor (s o).law (.inl rfl)
  have e : L≤propagatedCost ν L := le_max_left _ _
  exact ⟨t.1,t.2.2.1,(wick_covariance_bound (T.input o) (R.input o)
    (s o).pos (s o).nonneg (s o).small (T.ok o) (R.ok o)
    ((T.bounded o).enlarge ((le_max_left _ _).trans e))
    ((R.bounded o).enlarge ((le_max_right _ _).trans e))).1⟩

/-- Center all pairs before taking the sum. This removes constant
graphs, even if the individual reflected means do not vanish. -/
theorem Expanded.power {F : BoardTest s} (a : Expanded.{u,v,w,z} s F)
    (odd : ∀ o x,F o (slabReflection x)= -F o x) :
    ∃ C : ℝ,∀ o,MemLp (F o) 2 (s o).law ∧ testPower ν 1 (s o).ε (F o)≤C := by
  obtain ⟨ι,_,T,e⟩ := a
  choose c h using fun i j => term_pair (T i) (T j)
  refine ⟨∑ i,∑ j,c i j,?_⟩
  intro o
  have f (i) := (h i i o).1
  obtain ⟨g,b⟩ := finite_centered_pair (s o).law _ _ f f (fun i j => (h i j o).2.1)
  have eq := funext (e o)
  simp_rw [←e o] at g
  rw [←eq] at b
  have it : Integrable (F o) (s o).law := by
    rw [eq]
    exact integrable_finset_sum univ (fun i _ => f i)
  obtain ⟨m,p⟩ := reflected_power it g (odd o)
  refine ⟨m,p.trans_le ?_⟩
  change ‖centeredPair (s o).law (F o) (F o)/_‖≤_
  rw [b]
  simp only [sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => (h i j o).2.2))

end
end SlabHeat3D.EulerSum
