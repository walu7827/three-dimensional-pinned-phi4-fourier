import SlabHeat3D.Return42Identity
import SlabHeat3D.Return42Mirror
import SlabHeat3D.Return42Bounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

def rate42 (n : ℕ) (ε ξ R : ℝ) :=
  (Real.sqrt R)⁻¹+Real.sqrt ε+R*(ε+Real.sqrt (1/((n:ℝ)+1))+|ξ|)

theorem rate42_nonneg (n : ℕ) {ε ξ R : ℝ} (he : 0≤ε) (hr : 1≤R) : 0≤rate42 n ε ξ R := by
  have : 0<R := zero_lt_one.trans_le hr
  unfold rate42
  positivity

/-- Apply (120) for domination and (121) for convergence to precisely
the same normalized graph. Both estimates are uniform in outer time. -/
theorem normalized42_source (ν K L A : ℝ) (hν : 0<ν) (hl : 0≤L) (ha : 0≤A) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0≤C ∧
    ∀ (n M : ℕ) [NeZero M] (ε ξ : ℝ) (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (d : Site n M → ℂ), 0<n → (n:ℝ)≤A*M → (∀ i,‖d i‖≤K) →
      (∀ i,d (mirrorSite i)= -d i) → ∀ t,0≤t →
      let W := hartreeEnergyRoot n M hν zero_le_one he hs
      let z := sourceRead ν 1 ε (L*n) ξ (output42 W d t)
      ‖z‖≤C ∧ ∀ R,1≤R → R≤L*n → ‖z‖≤C*rate42 n ε ξ R := by
  let a : Unit → DiagramShape := fun _ => ⟨1,Fin 2,Fin 1⟩
  let b := fun i => (a i).withThree
  obtain ⟨D,h⟩ := r14_120 b ν (graph42Cost ν K) hν
  obtain ⟨E,F,ep,es,fp,f⟩ := r14_121_positions a ν (graph42Cost ν K) L A hν hl ha
  refine ⟨E,max (Real.sqrt L*D) F,ep,es,fp.trans (le_max_right _ _),?_⟩
  intro n M _ ε ξ he small hs d hn size bd odd t ht W z
  let X : ∀ i,(b i).Input n M := fun _ => graph42 d (physicalEvolution W t)
  have eqn : diagramSum b X W=output42 W d t := by
    funext x
    change (∑ _ : Unit,(graph42 d (physicalEvolution W t)).test W x)=_
    rw [Fintype.sum_unique,graph42_test hν he hs]
  have o : ∀ x,diagramSum b X W (slabReflection x)= -diagramSum b X W x :=
    eqn.symm ▸ output42_mirror hν he hs odd t
  have ok : ∀ i,(X i).admissible := fun _ => graph42_admissible _ _
  have bound : ∀ i,(X i).Bounded (graph42Cost ν K) :=
    fun _ => graph42_bound hν he hs bd ht
  unfold z
  rw [←eqn]
  constructor
  · obtain ⟨m,_,p,_⟩ := h n M ε 0 0 he hs X le_rfl le_rfl ok bound o
    rw [diagram_at_zero hν he hs b X] at m p
    have g := source_read_bound hν zero_le_one he hn ξ (by positivity : 0≤L*n) m
    exact g.trans ((mul_le_mul (short_window_rate (ξ:=ξ) n hl he).1
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans p)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_max_left _ _))
  · intro R hr rt
    exact (f n M ε ξ R he small hs X hn size hr rt
      (fun _ => ⟨(1 : Fin 2),graph42_legs d (physicalEvolution W t)⟩) ok bound o).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate42_nonneg n he hr))

end
end SlabHeat3D.EulerSum
