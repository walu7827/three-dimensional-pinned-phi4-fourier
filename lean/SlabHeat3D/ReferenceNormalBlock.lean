import SlabHeat3D.EnergyResponse
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "ρ" => referenceGibbs U

theorem chart_normal_map :
    MeasurePreserving (fun x => WithLp.toLp 2 (energyChart U x)) ρ (energyNormal J) := by
  have k := reference_gibbs_map (n:=n) (M:=M) hν hg he hs
  have m : Measurable (fun x => WithLp.toLp 2 (energyChart U x)) := by
    simp_rw [←encode_chart]
    exact (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp (encodePhase U).continuous.measurable
  refine ⟨m,?_⟩
  rw [←k.map_eq,Measure.map_map m k.measurable]
  have e : (fun x => WithLp.toLp 2 (energyChart U x)) ∘
      (fun y : EuclideanSpace ℝ J => decodePhase U⁻¹ (fun j => y j))=id := by
    funext y
    simp only [Function.comp_apply,←encode_chart,encode_decode hν hg he hs]
    rfl
  rw [e,Measure.map_id]

theorem reference_normal_block {ι : Type*} [Fintype ι] (v : ι → J → ℝ) :
    NormalBlock ρ (fun i x => v i ⬝ᵥ energyChart U x) := by
  let p := fun x => WithLp.toLp 2 (energyChart U x)
  have m : MeasurePreserving p ρ (energyNormal J) := chart_normal_map hν hg he hs
  have h := energy_normal_block v
  refine ⟨fun i => (h.meas i).comp m.measurable,fun i => (h.mem i).comp_measurePreserving m,
    fun i => (sample_integral m ((h.mem i).integrable (by norm_num))).2.trans (h.zero i),?_⟩
  intro c
  exact gaussian_pull (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h.meas i))
    (h.gaussian c) m

theorem reference_normal_pair (v w : J → ℝ) :
    (∫ x,(v ⬝ᵥ energyChart U x)*(w ⬝ᵥ energyChart U x) ∂ρ)=v ⬝ᵥ w := by
  have a := (energy_normal_block (fun _ : Unit => v)).mem ()
  have b := (energy_normal_block (fun _ : Unit => w)).mem ()
  exact (sample_integral (chart_normal_map hν hg he hs) (a.integrable_mul b)).2.trans
    (energy_read_pair v w)

theorem chart_normal_block {ι : Type*} [Fintype ι] (a : ι → J) :
    NormalBlock ρ (fun i x => energyChart U x (a i)) := by
  simpa only [single_dotProduct,one_mul] using
    reference_normal_block hν hg he hs (fun i => Pi.single (a i) 1)

theorem chart_normal_pair (a b : J) :
    (∫ x,energyChart U x a*energyChart U x b ∂ρ)=
      (Pi.single a 1 : J → ℝ) ⬝ᵥ Pi.single b 1 := by
  simpa only [single_dotProduct,one_mul] using
    reference_normal_pair hν hg he hs (Pi.single a 1) (Pi.single b 1)

end
end SlabHeat3D
