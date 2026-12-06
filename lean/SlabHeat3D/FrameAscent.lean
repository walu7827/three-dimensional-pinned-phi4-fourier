import SlabHeat3D.GradeFrame
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)
variable {B : ℝ} {k : ℕ}
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "liftF" => frameLift hν hg he

def frameColumn (b : Frame k) (i : Fin b.size) : Q (2*(k+1)+2) :=
  ⟨π₁ (2*k+4) (v (physical_trial_generator_temperate ν g ε 0 (b.degree i).temperate)),
    by rw [Nat.mul_succ]; exact Submodule.starProjection_apply_mem _ _⟩

def frameAscent (b : Frame k) (c : Frame (k+1)) :
    (Fin b.size → ℂ) →L[ℂ] (Fin c.size → ℂ) :=
  ∑ i, (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin b.size => ℂ) i).smulRight
    (fun j => (c.basis.repr (frameColumn hν hg he b i) j:ℂ))

theorem frame_ascent_exact (b : Frame k) (c : Frame (k+1)) (x : Fin b.size → ℂ) :
    liftF c (frameAscent hν hg he b c x)=
      ∑ i, x i • generatorBlock hν hg he (2*k+4) (b.degree i).temperate := by
  rw [frameAscent,ContinuousLinearMap.sum_apply,map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  change liftF c (x i • (fun j => (c.basis.repr (frameColumn hν hg he b i) j:ℂ)))=_
  rw [map_smul,frame_lift_repr]
  rfl

theorem frame_ascent_quartic (b : Frame k) (c : Frame (k+1)) (x : Fin b.size → ℂ) :
    liftF c (frameAscent hν hg he b c x)=(-ε) •
      ∑ i, x i • ι₀ (π₁ (2*k+4) (v (physical_quartic_ascent_degree (b.degree i)).temperate)) := by
  rw [frame_ascent_exact,Finset.smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [upper_block_quartic hν hg he (b.degree i),smul_comm]

end
end SlabHeat3D
