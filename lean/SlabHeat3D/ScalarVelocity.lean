import SlabHeat3D.AverageCoordinates
import SlabHeat3D.ScalarStrip
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

def boundedVelocity (R t : ℝ) (k : FrequencyTriple) : Prop :=
  |(k.1:ℝ)|≤R*t ∧ |(k.2.1:ℝ)|≤R*t ∧ |(k.2.2:ℝ)|≤R*t

theorem scalar_outside_velocity {A D : ℝ} (ap : 0<A) :
    ∃ R : ℝ,0<R ∧ ∀ m∈Set.Icc A D,∀ t : ℝ,0≤t → ∀ k,
      ¬boundedVelocity R t k → ‖scalarKernel m (-1) t k‖≤Real.exp (-t) := by
  obtain ⟨r,rp,strip⟩ := scalar_strip (D:=D) ap
  let R := (1+1/r+1)/r
  refine ⟨R,by unfold R; positivity,?_⟩
  intro m hm t ht k outside
  have mp := ap.trans_le hm.1
  have slice (a b d : ℝ) (n : ℤ) (far : R*t < |(n:ℝ)|)
      (u : ℂ) (hu : ‖u‖=1) (f : ℝ → ℂ)
      (eq : ∀ x : ℝ,f x=u*(harmonic n x*scalarSlice m t a b x)) :
      ‖angleMean d (d+2*π) f‖≤Real.exp (-t) := by
    rw [funext eq,angle_mean_const_mul,norm_mul,hu,one_mul]
    apply (harmonic_slice_decay rp (strip m hm t ht a b) n d).trans
    have e : r*R=1+1/r+1 := by unfold R; field_simp
    apply Real.exp_le_exp.mpr
    linarith only [mul_lt_mul_of_pos_left far rp,congrArg (fun v : ℝ => v*t) e]
  let f := fun z => character3 k z*latticePhase m (-1) t z
  apply triple_average_by_slice (f:=f) ((continuous_character3 k).mul (continuous_lattice_phase ..))
  unfold boundedVelocity at outside
  by_cases x : |(k.2.1:ℝ)|≤R*t
  · by_cases y : |(k.2.2:ℝ)|≤R*t
    · right; right; intro a b
      have far := lt_of_not_ge (fun h => outside ⟨h,x,y⟩)
      have h := slice a b (-π) k.1 far (harmonic k.2.2 b*harmonic k.2.1 a)
        (by simp [harmonic_norm]) (fun θ => f (θ,a,b)) (fun θ => by
          rw [scalar_slice_real mp]; unfold f character3; dsimp only; ring)
      rwa [show -π+2*π=π by ring] at h
    · right; left; intro θ a
      have h := slice θ a 0 k.2.2 (lt_of_not_ge y) (harmonic k.2.1 a*harmonic k.1 θ)
        (by simp [harmonic_norm]) (fun b => f (θ,a,b)) (fun b => by
          have e : latticeEnergy m (b,θ,a)=latticeEnergy m (θ,a,b) := by simp only [latticeEnergy]; ring
          simp only [scalar_slice_real mp,f,character3,latticePhase,e]; ring)
      rwa [zero_add] at h
  · left; intro θ b
    have h := slice θ b 0 k.2.1 (lt_of_not_ge x) (harmonic k.2.2 b*harmonic k.1 θ)
      (by simp [harmonic_norm]) (fun a => f (θ,a,b)) (fun a => by
        have e : latticeEnergy m (a,θ,b)=latticeEnergy m (θ,a,b) := by simp only [latticeEnergy]; ring
        simp only [scalar_slice_real mp,f,character3,latticePhase,e]; ring)
    rwa [zero_add] at h

/-- Only the negative time sign, at integer frequencies in a fixed
velocity box. For each t this is a supremum over finitely many values. -/
def scalarPeak (R m t : ℝ) :=
  sSup {v : ℝ | ∃ k,boundedVelocity R t k ∧ v=‖scalarKernel m (-1) t k‖}

theorem scalar_peak_nonneg (R m t : ℝ) : 0≤scalarPeak R m t :=
  Real.sSup_nonneg (by rintro _ ⟨k,_,rfl⟩; exact norm_nonneg _)

theorem scalar_peak_le {R m t D : ℝ} (rp : 0≤R) (ht : 0≤t)
    (h : ∀ k,boundedVelocity R t k → ‖scalarKernel m (-1) t k‖≤D) :
    scalarPeak R m t≤D := by
  have z : boundedVelocity R t 0 := by simp [boundedVelocity,mul_nonneg rp ht]
  exact csSup_le ⟨_,0,z,rfl⟩ (by rintro _ ⟨k,hk,rfl⟩; exact h k hk)

theorem both_signs_from_peak {R m t : ℝ}
    (far : ∀ k,¬boundedVelocity R t k → ‖scalarKernel m (-1) t k‖≤Real.exp (-t))
    (b : Bool) (k : FrequencyTriple) :
    ‖scalarKernel m (waveSign b) t k‖≤scalarPeak R m t+Real.exp (-t) := by
  have one (l : FrequencyTriple) :
      ‖scalarKernel m (-1) t l‖≤scalarPeak R m t+Real.exp (-t) := by
    by_cases h : boundedVelocity R t l
    · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
      apply le_csSup _ (show ‖scalarKernel m (-1) t l‖∈
        {v : ℝ | ∃ k,boundedVelocity R t k ∧ v=‖scalarKernel m (-1) t k‖} from ⟨l,h,rfl⟩)
      exact ⟨1,by rintro _ ⟨j,_,rfl⟩; exact scalar_kernel_unit_bound ..⟩
    exact le_add_of_nonneg_of_le (scalar_peak_nonneg ..) (far l h)
  cases b
  · exact one k
  · have e := one (-k)
    rw [scalar_kernel_conj,Complex.norm_conj] at e
    exact e

end
end SlabHeat3D
