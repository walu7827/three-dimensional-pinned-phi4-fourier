import SlabHeat3D.Ret218Point
import SlabHeat3D.Ret218Norm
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
/-- R24 (218), second line. At each fixed cutoff and level the positive
coefficient descent plus ε times the full return is o(ε) in the output
factorial H¹ norm. The size threshold precedes the physical frequency,
both input families and all displayed history choices. -/
theorem second218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K i : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      gradeH1218 B (fun r => down218 (W n s) (2*(l+i)+3) (Z (i+1) r)+
        ε n • slots203 (Z i r) (ret218 (W n s) B))≤δ*ε n := by
  intro K i δ dp
  let k := 2*(l+i)+3
  let C := tripleCost218 ν k+6
  let T := timeFactor218 B (k+1)
  have cp : 0≤C := add_nonneg (tripleCost_nonneg218 ..) (by norm_num)
  have tp : 0≤T := Real.sqrt_nonneg _
  let d := δ/(T*C+1)
  have small : 0<d := by unfold d; positivity
  have pay : T*C*d≤δ := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) small.le).trans_eq ?_
    exact mul_div_cancel₀ δ (by positivity : T*C+1≠0)
  have cd := (contDiff_infty_iff_deriv.mp cw).2
  have sd := tsupport_deriv_subset.trans sw
  filter_upwards [old_time_physical218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i d small,
    integral_return218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i d small,
    integral_return218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w) cd sd K i d small,
    eventually_gt_atTop 0] with n old v j hn
  obtain ⟨s,old⟩ := old
  obtain ⟨_,v⟩ := v
  obtain ⟨_,j⟩ := j
  refine ⟨s,?_⟩
  intro η f hf x hx y hy H Z
  let E := secondError218 (W n s) (ε n) P Q K H
  have h := second_deriv218 (W n s) (ε n) P Q K H cw sw i
  have h' := second_deriv218 (W n s) (ε n) P Q K H cd sd i
  have eq : deriv (E w B i)=E (deriv w) B i := funext fun r => (h r).deriv
  have bound : gradeH1218 B (E w B i)≤T*(ε n*(C*d)) := by
    refine grade_bound218 (k:=k) hb.le (continuous_iff_continuousAt.mpr fun r =>
      (h r).continuousAt) ?_ (mul_nonneg (a n) (mul_nonneg cp small.le)) ?_
    · rw [eq]
      exact continuous_iff_continuousAt.mpr fun r => (h' r).continuousAt
    · rw [eq]
      intro r hr
      have q := old η f hf x hx y hy r hr
      refine ⟨second_point218 (ε n) P Q K H w p (a n) s hn cw.continuous sw i hr.1
        (fun e he σ c => (q e he σ c).1) (v η f hf x hx y hy r hr),
        second_point218 (ε n) P Q K H (deriv w) p (a n) s hn cd.continuous sd i hr.1
          ?_ (j η f hf x hx y hy r hr)⟩
      intro e he σ c
      rw [←(piece_deriv218 (W n s) (ε n) P Q K H cw sw i r).deriv]
      exact (q e he σ c).2
  exact bound.trans ((show T*(ε n*(C*d))=T*C*d*ε n by ring).trans_le
    (mul_le_mul_of_nonneg_right pay (a n)))

end
end SlabHeat3D.EulerSum
