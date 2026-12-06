import SlabHeat3D.Opposite44Flip
import SlabHeat3D.Opposite44Overlap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Ω" => PacketIndex n M × WaveCircle

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)

def propagated44 (W : Root) (t : ℝ) (v : J → ℂ) := modeRead44 L (slabEvolution W t v)

def overlapRead44 (W : Root) (t : ℝ) (u : Fin (n+1) → ℂ) (q : Ω) :=
  overlap44 (propagated44 L W t (modeRead44 F (slabPacket u q)))
    (propagated44 R W t (slabPacket u q))

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

theorem propagated44_bound {b t : ℝ} (bp : 0≤b) (ht : 0≤t)
    (h : ∀ v : J → ℂ,cLength (modeRead44 L v)≤b*cLength v) (v : J → ℂ) :
    cLength (propagated44 L U t v)≤b*cLength v :=
  (h _).trans (mul_le_mul_of_nonneg_left (slab_evolution_contract p a s ht v) bp)

theorem propagated44_error {b t : ℝ} (bp : 0≤b) (ht : 0≤t)
    (h : ∀ v : J → ℂ,cLength (modeRead44 L v)≤b*cLength v) (v w : J → ℂ) (c : ℂ) :
    cLength (propagated44 L U t v-c • propagated44 L U t w)≤b*cLength (v-c • w) := by
  have e := propagated44_bound L p a s bp ht h (v-c • w)
  rw [propagated44,slab_evolution_sub,slab_evolution_smul] at e
  have d (x y : J → ℂ) : modeRead44 L (x-c • y)=modeRead44 L x-c • modeRead44 L y := by
    funext i
    simp only [modeRead44,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
      mul_left_comm _ c,←mul_sum]
  rw [d] at e
  exact e

/-- One bound for the frame integral, independent of time, centre,
carrier, polarization, and both periods. -/
theorem overlapRead44_bound :
    ∃ C : ℝ,∀ (n M : ℕ) [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
      (t : ℝ),0≤t → ∀ u,cMass u=1 → ∀ q,
        overlapRead44 L R F (hartreeEnergyRoot n M p zero_le_one a s) t u q≤C := by
  obtain ⟨l,lp,x⟩ := slab_quantize_bound L
  obtain ⟨r,rp,y⟩ := slab_quantize_bound R
  obtain ⟨f,_,z⟩ := slab_quantize_bound F
  refine ⟨l*f*r,?_⟩
  intro n M _ ν ε p a s t ht u hu q
  have v : cLength (slabPacket u q)=1 := by rw [cLength,packet_unit hu,Real.sqrt_one]
  have b := propagated44_bound L p a s lp ht (x n M) (modeRead44 F (slabPacket u q))
  have c := b.trans (mul_le_mul_of_nonneg_left (z n M (slabPacket u q)) lp)
  have d := propagated44_bound R p a s rp ht (y n M) (slabPacket u q)
  rw [v,mul_one] at c d
  exact (overlap44_bound _ _).trans (mul_le_mul c d (coeff_nonneg _) ((coeff_nonneg _).trans c))

end
end SlabHeat3D.EulerSum
