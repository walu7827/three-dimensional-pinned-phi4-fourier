import SlabHeat3D.Clock211Power
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
open scoped SchwartzMap FourierTransform
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
open scoped ContDiff

include scale hd aspect in
/-- R24 §2 after (212). Fix the spatial polynomial first, then choose
one time test per frequency. It works on both seeds and both final weights,
with or without the sum over legs. The smooth pairings still have to vanish. -/
theorem physical_clock211 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (j : ℕ) {δ : ℝ} (h : 0<δ) :
    ∃ P Q : RealPoly211,
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) ∧
      ∀ η : ℝ,∃ w : ℝ → ℂ,ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioo 0 B ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ∀ f,f=faceHessian (W n s) (η/n) ∨
          f=productInput (W n s) (wrappedWindow g n) B η u →
        ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) j).val ∨
          x=phaseV211 (W n s) B (η/n) (halfSlots f) j →
        let Y := slots203 x (D206 ν)
        let Z := slots203 x (board211 P Q (energyDriftMatrix (W n s))ᵀ)
        let F := fun z => slabRead ν 1 (ε n) B (fun r =>
          complexObservable p zero_le_one (a n) (W n s) (d:=layerPred j+1) (w r • z))
        ‖bracket196 p (a n) s B η x-F x‖<δ ∧
        ‖bracket196 p (a n) s B η Y-F Z‖<δ := by
  obtain ⟨P,Q,v,⟨K,b⟩,e⟩ := physical_approx211 p a scale hd aspect hb g hg u j (half_pos h)
  refine ⟨P,Q,fun n M _ => (v n M).trans (half_le_self h.le),fun η => ?_⟩
  obtain ⟨w,c,d,t,q⟩ := fixed_clock211 (ν:=ν) (layerPred j+1) hb η K (half_pos h)
  refine ⟨w,c,d,t,?_⟩
  filter_upwards [b,e η,small199 (ν:=ν) a scale (layerPred j+2),eventually_gt_atTop 0]
    with n N E sm hn
  obtain ⟨s,k⟩ := N
  obtain ⟨_,l⟩ := E
  refine ⟨s,fun f hf x hx => ?_⟩
  obtain ⟨r,z⟩ := k η f hf x hx
  have u₀ := q (M:=m n) p (a n) s hn (sm _ (by simp))
  refine ⟨(u₀ x r).trans (half_lt_self h),?_⟩
  have v₁ := (l f hf x hx).2
  have v₂ := u₀ _ z
  rw [←dist_eq_norm] at v₁ v₂ ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add v₁ v₂).trans_eq (add_halves δ))

end
end SlabHeat3D.EulerSum
