import SlabHeat3D.GradeTerminal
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
local notation "H" => Lp ℂ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "N" => (n:ℝ)
variable (hn : 0<n)
local notation "F" => sourceFunctional (M:=M) hν hg he hn
local notation "K" => clockPair (n:=n) (M:=M) ν g ε

def slabRead (ν g ε B : ℝ) (f : ℝ → Lp ℂ 2 (gibbs n M ν g ε)) : ℂ :=
  ∫ r in (0:ℝ)..B, clockPair ν g ε B (f r) r

local notation "Λ" => slabRead (n:=n) (M:=M) ν g ε
include hν hg he hn
variable {B : ℝ}

theorem slab_read_add (hb : 0≤B) {f g₁ : ℝ → H} (a : ContinuousOn f (Icc 0 B)) (b : ContinuousOn g₁ (Icc 0 B)) :
    Λ B (f+g₁)=Λ B f+Λ B g₁ := by
  have e (r : ℝ) : K B ((f+g₁) r : H) r=K B (f r) r+K B (g₁ r) r := by
    simp only [←clock_functional_eq hν hg he hn,Pi.add_apply,map_add]
  unfold slabRead
  simp_rw [e]
  exact intervalIntegral.integral_add
    ((clock_read_cont hν hg he hn a).intervalIntegrable_of_Icc hb)
    ((clock_read_cont hν hg he hn b).intervalIntegrable_of_Icc hb)

theorem slab_read_sub (hb : 0≤B) {f g₁ : ℝ → H} (a : ContinuousOn f (Icc 0 B)) (b : ContinuousOn g₁ (Icc 0 B)) :
    Λ B (f-g₁)=Λ B f-Λ B g₁ := by
  have e (r : ℝ) : K B ((f-g₁) r : H) r=K B (f r) r-K B (g₁ r) r := by
    simp only [←clock_functional_eq hν hg he hn,Pi.sub_apply,map_sub]
  unfold slabRead
  simp_rw [e]
  exact intervalIntegral.integral_sub
    ((clock_read_cont hν hg he hn a).intervalIntegrable_of_Icc hb)
    ((clock_read_cont hν hg he hn b).intervalIntegrable_of_Icc hb)

theorem slab_read_smul (B t : ℝ) (f : ℝ → H) : Λ B (t • f)=t • Λ B f := by
  unfold slabRead
  simp only [←clock_functional_eq hν hg he hn,Pi.smul_apply,map_smul,
    intervalIntegral.integral_smul]

theorem slab_read_parts (hb : 0≤B) {Z D W : ℝ → H}
    (z : ContinuousOn Z (Icc 0 B)) (d : ContinuousOn D (Icc 0 B)) (w : ContinuousOn W (Icc 0 B))
    (dz : ∀ r ∈ Ioo 0 B, HasDerivAt Z (D r) r)
    (p : ∀ r ∈ Ioo 0 B, OnGenerator ν g ε (Z r) (W r))
    (a : Z 0=0) (b : F 0 (Z B)=0) :
    Λ B D=N • Λ B W := by
  apply sub_eq_zero.mp
  have u : ContinuousOn (N • W) (Icc 0 B) := w.const_smul N
  rw [←slab_read_smul hν hg he hn]
  refine (slab_read_sub hν hg he hn hb d u).symm.trans ?_
  unfold slabRead
  simp only [Pi.sub_apply,Pi.smul_apply]
  rw [clock_parts hν hg he hn hb z d w dz p]
  unfold clockPair
  simp only [←functional_pair hν hg he hn,sub_self,mul_zero,b,a,map_zero,smul_zero,sub_zero]

end
end SlabHeat3D
