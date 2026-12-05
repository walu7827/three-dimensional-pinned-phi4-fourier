import SlabHeat3D.SlabDuhamel
import SlabHeat3D.CausalIntegral
import SlabHeat3D.LengthIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {y f : ℝ → SlabCoord (Site n M) → ℂ}

/-- Apply Duhamel before taking the length. Both the full energy and
the two faces use this estimate with the same initial discrepancy. -/
theorem observed_duhamel {ι : Type*} [Fintype ι] (o : ι → E) (v : E → ℂ)
    (cf : Continuous f)
    (dy : ∀ t i,HasDerivAt (fun a => y a i)
      ((complexStiffness (energyDriftMatrix U) *ᵥ y t) i+f t i) t)
    {t : ℝ} (ht : 0≤t) :
    cLength (fun i => slabEvolution U t v (o i)-y t (o i))≤
      cLength (fun i => slabEvolution U t (v-y 0) (o i))+
      ∫ s in Set.Icc 0 t,cLength (fun i => slabEvolution U (t-s) (f s) (o i)) := by
  let k := fun s i => slabEvolution U (t-s) (f s) (o i)
  have c (i : ι) : Continuous (fun s => k s i) :=
    slab_evolution_cont U (continuous_const.sub continuous_id') cf (o i)
  have e : (fun i => slabEvolution U t v (o i)-y t (o i))=
      (fun i => slabEvolution U t (v-y 0) (o i))-
      (fun i => ∫ s in Set.Icc 0 t,k s i) := by
    funext i
    simp only [Pi.sub_apply,slab_evolution_sub,k,←slab_duhamel U cf dy ht]
    abel
  rw [e]
  exact (coeff_sub _ _).trans (add_le_add le_rfl
    (length_integral_le (f:=k) (fun i => (c i).integrableOn_Icc)
      (reading_length_cont c).integrableOn_Icc (Eventually.of_forall fun _ => le_rfl)))

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

theorem energy_duhamel_bound (v : E → ℂ) (cf : Continuous f)
    (dy : ∀ t i,HasDerivAt (fun a => y a i)
      ((complexStiffness (energyDriftMatrix A) *ᵥ y t) i+f t i) t)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    cLength (slabEvolution A t v-y t)≤
      cLength (v-y 0)+∫ s in Set.Icc 0 T,cLength (f s) := by
  have c : Continuous (fun s => cLength (f s)) :=
    reading_length_cont (fun i => (continuous_apply i).comp cf)
  have k : Continuous (fun s => cLength (slabEvolution A (t-s) (f s))) :=
    reading_length_cont (slab_evolution_cont A (continuous_const.sub continuous_id') cf)
  apply (observed_duhamel A id v cf dy ht.1).trans
  refine add_le_add (slab_evolution_contract hν he hs ht.1 _) ?_
  apply le_trans _ (time_mass_mono c (fun _ => coeff_nonneg _) le_rfl ht.2)
  exact setIntegral_mono_on k.integrableOn_Icc c.integrableOn_Icc measurableSet_Icc
    (fun _ hs' => slab_evolution_contract hν he hs (sub_nonneg.mpr hs'.2) _)

end
end SlabHeat3D
