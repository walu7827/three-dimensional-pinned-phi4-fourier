import SlabHeat3D.LocalCoefficient
import SlabHeat3D.SeparateSteps
import SlabHeat3D.FrameCellIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

def localFour (f g p r : PacketPoint → ℂ) (X : ℝ) :=
  ∑' h : RelativeStep,localCoefficient f X h*localCoefficient g X h*
    localCoefficient p X h*localCoefficient r X h

private theorem shorten_sum (H : Finset RelativeStep) (inj : Set.InjOn (wrapStep n M) H)
    (a : I) (f : I → ℂ) (support : ∀ b,f b≠0 → ∃ h ∈ H,b=a+wrapStep n M h) :
    (∑ b,f b)=∑ h ∈ H,f (a+wrapStep n M h) := by
  let k := fun h => a+wrapStep n M h
  have e : Set.InjOn k H := fun _ hx _ hy h => inj hx hy (add_left_cancel h)
  rw [←sum_image (f:=f) e]
  symm
  refine sum_subset (subset_univ _) fun b _ h => ?_
  by_contra w
  obtain ⟨u,hu,t⟩ := support b w
  exact h (mem_image.mpr ⟨u,hu,t.symm⟩)

theorem four_grid_integral (H : Finset RelativeStep) (inj : Set.InjOn (wrapStep n M) H)
    (A B C D : I → I → ℂ) (s : ∀ a b,A a b≠0 → ∃ h ∈ H,b=a+wrapStep n M h) :
    fourMean (Function.uncurry A) (Function.uncurry B) (Function.uncurry C) (Function.uncurry D)=
      ∫ q,∑ h ∈ H,
        let a := frameAddress n M q
        let b := a+wrapStep n M h
        A a b*B a b*C a b*D a b ∂frameLaw := by
  let f := fun a b => A a b*B a b*C a b*D a b
  have e (a : I) := shorten_sum H inj a (f a) (fun b h => s a b
    (fun w => h (by simp [f,w])))
  have v := (frame_cell_integral (n:=n) (M:=M)
    (fun a _ => ∑ b,f a b) (fun _ => integrable_const _)).2
  simp only [integral_const,probReal_univ,one_smul,Complex.real_smul,Complex.ofReal_inv,one_div,inv_mul_eq_div] at v
  rw [fourMean,Fintype.sum_prod_type]
  refine v.symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun q => e (frameAddress n M q))

theorem position_integral {f : ℝ → ℂ} (c : Continuous f) :
    (∫ q : FrameSpace,f q.2.1 ∂frameLaw)=∫ X in (0:ℝ)..1,f X := by
  have p : MeasurePreserving (fun q : FrameSpace => q.2.1) frameLaw cellLaw :=
    measurePreserving_fst.comp measurePreserving_snd
  have e := integral_map p.measurable.aemeasurable
    (c.stronglyMeasurable.aestronglyMeasurable (μ:=frameLaw.map (fun q : FrameSpace => q.2.1)))
  rw [p.map_eq] at e
  rw [←e,cellLaw,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

end
end SlabHeat3D
