import SlabHeat3D.PacketMirrorTest
import SlabHeat3D.HartreePerturbation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "I" => Site n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "C₀" => hartreeProfile n M p zero_le_one he s
open Matrix

/-- The physical momentum derivative at the exchanged site is the
derivative along the reflected momentum direction. -/
theorem mirror_perturbation {f : Ph → ℂ} (d : Differentiable ℝ f)
    (odd : ∀ x,f (slabReflection x)= -f x) (x : Ph) :
    hartreePerturbation C₀ f (slabReflection x)= -hartreePerturbation C₀ f x := by
  let L : Ph →L[ℝ] Ph :=
    { toFun := slabReflection
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by
        unfold slabReflection
        apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
          simp only [Function.comp_apply] <;> fun_prop }
  have twice (i : I) : mirrorSite (mirrorSite i)=i :=
    Sum.inl.inj (packet_mirror_twice (.inl i))
  have a (i : I) : L (momentumDirection i)=momentumDirection (mirrorSite i) := by
    change (0,(Pi.single i (1:ℝ)) ∘ mirrorSite)=((0,Pi.single (mirrorSite i) 1) : Ph)
    congr 1
    funext j
    obtain ⟨k,rfl⟩ := mirrorSite.surjective j
    simp [Pi.single_apply,twice]
  have h := (d (L x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [show f ∘ L= -f from funext odd] at h
  have g := h.unique (d x).hasFDerivAt.neg
  unfold hartreePerturbation
  rw [←mirrorSite.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have b := DFunLike.congr_fun g (momentumDirection i)
  rw [ContinuousLinearMap.comp_apply,a,ContinuousLinearMap.neg_apply] at b
  change fderiv ℝ f (slabReflection x) (momentumDirection (mirrorSite i))= _ at b
  rw [physical_hartree_mirror p zero_le_one he s,b,mul_neg]
  simp only [slabReflection,Function.comp_apply,twice]

end
end SlabHeat3D
