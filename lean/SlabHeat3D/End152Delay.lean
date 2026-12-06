import SlabHeat3D.End152Kernel
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

/-- Every microscopic time in Q is nonnegative. Expand only on this
fixed slab, so the finite sum requires no dimension-dependent estimate. -/
theorem q152_late {T : ℝ} (A : ℝ → Mat)
    (late : ∀ b e,LatePhaseZero (fun _ => 1) n T (fun η => A η b e))
    {v w y z : Fin 4} (h : once152 v w y z) (b e : J) :
    LatePhaseZero (fun _ => 1) n T (fun η => q152 U K Δ ε (A η) v w y z 0 T (η/n) b e) := by
  let f := fun j : J × J => kernel152 p a s (flat152 (Pi.single j 1)) v w y z b e
  have t (j) : Continuous (f j) := kernel152_cont p a s _ _ _ _ _ _ _
  have i (j) : IntegrableOn (f j) (Icc 0 T) := (t j).integrableOn_Icc
  let g := fun (j : J × J) (η : ℝ) =>
    (∫ u in Icc 0 T,portPhase (η/n) u*f j u)*A η j.1 j.2
  have eq : (fun η => q152 U K Δ ε (A η) v w y z 0 T (η/n) b e)=fun η => ∑ j,g j η := by
    funext η
    change (∫ u in Icc 0 T,portPhase (η/n) u*kernel152 p a s (A η) v w y z b e u)=_
    simp_rw [kernel152_coordinates p a s h b e _ (A η),Finset.mul_sum,←mul_assoc]
    have m (j : J × J) : IntegrableOn
        (fun u => portPhase (η/n) u*kernel152 p a s (flat152 (Pi.single j 1)) v w y z b e u*A η j.1 j.2)
        (Icc 0 T) := (((phase_cont (η/n)).mul (t j)).mul continuous_const).integrableOn_Icc
    rw [integral_finset_sum univ (fun j _ => m j)]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
  rw [eq]
  have pos : ∀ᵐ u ∂volume.restrict (Icc 0 T),0≤u :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ h => h.1
  exact late_phase_sum univ g fun j _ => (late j.1 j.2).delay pos (i j)

def rawQ152 (A : Mat) (T ξ : ℝ) : Mat :=
  collect152 fun v w y z => q152 U K Δ ε A v w y z 0 T ξ

theorem rawQ152_late {T : ℝ} (A : ℝ → Mat)
    (late : ∀ b e,LatePhaseZero (fun _ => 1) n T (fun η => A η b e)) (b e : J) :
    LatePhaseZero (fun _ => 1) n T (fun η => rawQ152 p a s (A η) T (η/n) b e) := by
  simp only [rawQ152,collect152,Matrix.sum_apply]
  exact late_phase_sum labels152 _ fun j _ => q152_late p a s A late (labels152_once j) b e

end
end SlabHeat3D.EulerSum
