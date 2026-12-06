import SlabHeat3D.BareFourVolume
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- The two limits in R9 at fixed short time. The bound only needs
to be uniform in the sizes and approximation orders on this interval. -/
structure BareTimePass (L : ℝ) (A : ℕ → ℕ → ℝ → ℂ) (B : ℕ → ℝ → ℂ) (C : ℝ → ℂ) : Prop where
  cont : ∀ j n,Continuous (A j n)
  bound : ∃ K : ℝ,∀ j n t,t ∈ Icc (0:ℝ) L → ‖A j n t‖≤K
  size : ∀ j t,t ∈ Icc (0:ℝ) L → Tendsto (fun n => A j n t) atTop (𝓝 (B j t))
  input : ∀ t,t ∈ Icc (0:ℝ) L → Tendsto (fun j => B j t) atTop (𝓝 (C t))

variable {A D : ℕ → ℕ → ℝ → ℂ} {B E : ℕ → ℝ → ℂ} {C F : ℝ → ℂ}

theorem bare_time_combine (a : BareTimePass L A B C) (b : BareTimePass L D E F) :
    BareTimePass L (fun j n t => 6*A j n t+18*D j n t)
      (fun j t => 6*B j t+18*E j t) (fun t => 6*C t+18*F t) := by
  obtain ⟨K,h⟩ := a.bound
  obtain ⟨H,g⟩ := b.bound
  refine ⟨fun j n => (continuous_const.mul (a.cont j n)).add (continuous_const.mul (b.cont j n)),
    ⟨6*K+18*H,fun j n t ht => ?_⟩,
    fun j t ht => ((a.size j t ht).const_mul _).add ((b.size j t ht).const_mul _),
    fun t ht => ((a.input t ht).const_mul _).add ((b.input t ht).const_mul _)⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  norm_num
  linarith [h j n t ht,g j n t ht]

private theorem pass_one {u : ℕ → ℝ → ℂ} {v : ℝ → ℂ} {K : ℝ}
    (a : ∀ j,AEStronglyMeasurable (u j) (volume.restrict (Ioc 0 L)))
    (b : ∀ j t,t ∈ Icc (0:ℝ) L → ‖u j t‖≤K)
    (h : ∀ t,t ∈ Icc (0:ℝ) L → Tendsto (fun j => u j t) atTop (𝓝 (v t))) :
    IntegrableOn v (Ioc 0 L) ∧
    Tendsto (fun j => ∫ t in Ioc 0 L,u j t) atTop (𝓝 (∫ t in Ioc 0 L,v t)) := by
  have d : ∀ᵐ t ∂volume.restrict (Ioc 0 L),t ∈ Icc (0:ℝ) L :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ p => ⟨p.1.le,p.2⟩
  have e := d.mono h
  refine ⟨(integrable_const K).mono' (aestronglyMeasurable_of_tendsto_ae atTop a e)
    (d.mono fun t p => le_of_tendsto' (h t p).norm (fun j => b j t p)),
    tendsto_integral_of_dominated_convergence (fun _ => K) a (integrable_const K)
      (fun j => d.mono (b j)) e⟩

theorem bare_time_integral (a : BareTimePass L A B C) :
    (∀ j,IntegrableOn (B j) (Ioc 0 L) ∧
      Tendsto (fun n => ∫ t in Ioc 0 L,A j n t) atTop (𝓝 (∫ t in Ioc 0 L,B j t))) ∧
    IntegrableOn C (Ioc 0 L) ∧
    Tendsto (fun j => ∫ t in Ioc 0 L,B j t) atTop (𝓝 (∫ t in Ioc 0 L,C t)) := by
  obtain ⟨K,h⟩ := a.bound
  have b (j) := pass_one (fun n => (a.cont j n).aestronglyMeasurable) (h j) (a.size j)
  exact ⟨b,pass_one (fun j => (b j).1.aestronglyMeasurable)
    (fun j t p => le_of_tendsto' (a.size j t p).norm (fun n => h j n t p)) a.input⟩

end
end SlabHeat3D
