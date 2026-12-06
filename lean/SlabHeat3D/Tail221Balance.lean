import SlabHeat3D.Tail221Terminal
import SlabHeat3D.Tower214Physical
import SlabHeat3D.Down220Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- R24 (221) after discarding both exterior terms. At the growing
last index the same-degree term still has no incoming descent. -/
theorem balance221 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let U := W n s
      let A := drift214 U (ε n) P Q
      let Z := state214 U (ε n) P Q K H w
      let z := wave220 p (a n) s B P Q K H w cw.continuous
      let b := fun i r => complexObservable p zero_le_one (a n) U
        ((n:ℝ) • slots203 (Z i r) A-damping214 l K i • Z i r)
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      let same := fun i => b i-(n:ℝ) • layerSame p zero_le_one (a n) (z i)
      let down := fun i => (n:ℝ) • layerDown p zero_le_one (a n) (z i)
      let j := last221 K n
      ‖F (fun r => complexObservable p zero_le_one (a n) U (w r • y))+
        (∑ i ∈ Finset.range j,F (same i-down (i+1)))+F (same j)‖≤t := by
  intro K t tp
  filter_upwards [terminal221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K _ (half_pos tp),
    first220 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw K _ (half_pos tp),
    eventually_gt_atTop 0] with n last first hn
  obtain ⟨s,last⟩ := last
  obtain ⟨_,first⟩ := first
  refine ⟨s,fun η f hf x hx y hy => ?_⟩
  have e := balance214 p (a n) s hn hb.le P Q K (last221 K n) (l:=l) y w cw.continuous
  have a₀ := first η f hf x hx y hy
  have b₀ := last η f hf x hx y hy
  dsimp only at e a₀ b₀ ⊢
  refine le_trans ?_ (show t/2+t/2=t by ring).le
  refine le_trans ?_ (add_le_add a₀ b₀)
  refine le_trans ?_ (norm_add_le ..)
  apply le_of_eq
  congr 1
  rw [eq_comm,sub_eq_zero] at e
  rw [←e]
  unfold wave220
  abel

end
end SlabHeat3D.EulerSum
