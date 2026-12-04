import SlabHeat3D.GradeTower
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
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "N" => (n:ℝ)
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)
local notation "Λ" => slabRead (n:=n) (M:=M) ν g ε
variable {B : ℝ} {k : ℕ}
local notation "Wave" => GradeCurve (n:=n) (M:=M) hν hg he B
local notation "Lo" => layerDown hν hg he
local notation "Mid" => layerSame hν hg he
local notation "Hi" => layerUp hν hg he
local notation "Dt" => layerSlope hν hg he
local notation "Frame" => GradeFrame (n:=n) (M:=M) hν hg he
local notation "liftF" => frameLift hν hg he
local notation "sol" => towerSolution hν hg he
local notation "drift" => towerDrift hν hg he

/-- Signed upper polynomial before multiplication by epsilon.
This definition also applies when epsilon is zero. -/
def layerRaise (z : Wave k) (t : ℝ) : H :=
  -(∑ i, z.c i t • ι₀ (π₁ (2*k+4) (v (physical_quartic_ascent_degree (z.degree i)).temperate)))

theorem layer_up_factor (z : Wave k) : Hi z=ε • layerRaise hν hg he z := by
  funext t
  rw [layer_up_quartic,Pi.smul_apply,layerRaise,neg_smul,smul_neg]

/-- Finite physical identity with the triangular system solved. D is the
whole prescribed same-level coefficient operator, including damping. -/
theorem solved_tower_identity (hn : 0<n) (hb : 0≤B) (m : ℕ) (b : ∀ i, Frame (k+i))
    (D : ∀ i, (Fin (b i).size → ℂ) →L[ℝ] (Fin (b i).size → ℂ))
    (f : ℝ → Fin (b 0).size → ℂ) (hf : Continuous f) :
    let z := sol B b D f hf
    let a := drift b D f
    0=Λ B (fun t => liftF (b 0) (f t))-N • Λ B (Lo (z 0))+
      (∑ i ∈ Finset.range m, Λ B (a i-N • Mid (z i)-N • Lo (z (i+1))))+
      Λ B (a m-N • Mid (z m))-(N*ε) • Λ B (layerRaise hν hg he (z m)) := by
  let z := sol B b D f hf
  let a := drift b D f
  let u := fun t => liftF (b 0) (f t)
  have c : ContinuousOn u (Icc 0 B) := ((liftF (b 0)).continuous.comp hf).continuousOn
  have p : ∀ i≤m, ContinuousOn (a i) (Icc 0 B) :=
    fun i _ => (tower_drift_cont hν hg he b D f hf i).continuousOn
  have q : ∀ r ∈ Ioo 0 B, Dt (z 0) r=u r+a 0 r :=
    fun r _ => tower_slope hν hg he b D f hf 0 r
  have e := finite_layer_identity hν hg he hn hb m z u a c p q
    (fun i _ r _ => tower_step hν hg he b D f hf i r)
  rw [layer_up_factor,slab_read_smul hν hg he hn,smul_smul] at e
  exact e

end
end SlabHeat3D
