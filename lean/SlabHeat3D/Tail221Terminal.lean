import SlabHeat3D.Tail221States
import SlabHeat3D.Tail221Discount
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
/-- Last line of R24 (221) with the true Gibbs grade, original clock
and growing cutoff. The size threshold is uniform over the inputs. -/
theorem terminal221 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      let O := complexObservable p zero_le_one (a n) (W n s) (d:=2*(l+last221 K n)+4)
      ‖((n:ℝ)*ε n) • slabRead ν 1 (ε n) B
        (fun r => O (complexRaise (W n s)⁻¹ (Z (last221 K n) r)))‖≤t := by
  intro K t tp
  obtain ⟨H,hp,scaleH⟩ := board190_scale a scale
  obtain ⟨c,cp,states⟩ := states221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  obtain ⟨C,cp',cost⟩ := read_cost221 l ν hb.le (zero_le_one.trans hp) cp
  filter_upwards [states,scaleH,eventually_gt_atTop 0,
    degree_small221 l K (fullGradeExponent ν 1) H,
    (last_zero221 l K cp').eventually_le_const tp] with n z h hn small pay
  obtain ⟨s,z⟩ := z
  refine ⟨s,fun η f hf x hx y hy => ?_⟩
  dsimp only
  let i := last221 K n
  let k := 2*(l+i)+3
  let Y := start214 (l:=l) y
  have d := state_deriv218 (W n s) (ε n) P Q K Y cw sw i
  have v := state_cont214 (W n s) (ε n) P Q K Y (cw.continuous_deriv (by simp)) i
  have r := raised_read221 (k:=k) p (a n) s hn hb.le (small _ (a n) h) v d
    (mul_nonneg (Real.exp_pos _).le (product_pos215 l K i).le) (z η f hf x hx y hy K i)
  have nh : 0≤(n:ℝ)*ε n := mul_nonneg (by positivity) (a n)
  have b : (n:ℝ)*ε n≤Real.sqrt n*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    rw [mul_left_comm,Real.mul_self_sqrt (Nat.cast_nonneg n),mul_comm]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nh]
  refine (mul_le_mul b r (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hp))).trans ?_
  refine le_trans ?_ pay
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost i) (Real.sqrt_nonneg (n:ℝ))) (product_pos215 l K i).le
  exact le_trans (le_of_eq (by dsimp only [k,i] at *; ring)) e

end
end SlabHeat3D.EulerSum
