import SlabHeat3D.Pair218Mark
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

include a scale in
theorem budget218 (ν : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop,ε n*Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)≤1/10 := by
  apply ((coupling198 a scale).mul_const _).eventually_le_const
  rw [zero_mul]
  norm_num

include scale hd aspect in
/-- R24 (218), third line at layer zero. Both the state and its actual
time derivative use (217) at zero delay, uniformly in the cutoff. -/
theorem third_zero218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ K : ℕ,
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ‖((n:ℝ)*ε n) • read218 p (a n) s B (same218 (W n s) (2*l+1) ∘ Z 0)‖≤δ := by
  intro δ dp
  obtain ⟨_,_,e,ez,q⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨_,_,f,fz,v⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (cw.continuous_deriv (by simp))
  let C := sameCost218 ν (2*l+1)
  let T := readCost218 B (2*l+1)
  have cp : 0≤C := by unfold C sameCost218; positivity
  have sc : Tendsto (fun n : ℕ => Real.sqrt n*ε n) atTop (𝓝 (Real.sqrt ℓ)) := by
    refine scale.sqrt.congr' (Eventually.of_forall fun n => ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (a n)]
  have zero : Tendsto (fun n : ℕ => Real.sqrt n*ε n*(T*(C*(|e n|+|f n|)))) atTop (𝓝 0) := by
    simpa using sc.mul (((ez.abs.add fz.abs).const_mul C).const_mul T)
  filter_upwards [q,v,budget218 a scale ν (2*l+1),zero.eventually_le_const dp,
    eventually_gt_atTop 0] with n h j small z hn
  obtain ⟨s,h⟩ := h
  obtain ⟨_,j⟩ := j
  have sn : 0<Real.sqrt n := by positivity
  have en := a n
  refine ⟨s,?_⟩
  intro η F hf x hx y hy K
  dsimp only
  let H := start214 (l:=l) y
  let L := same218 (W n s) (2*l+1)
  have b := read_bound218 p (a n) s hn hb.le small
    (by positivity : 0≤C*((|e n|+|f n|)/Real.sqrt n))
    (L.continuous.comp (state_cont214 (W n s) (ε n) P Q K H (cw.continuous_deriv (by simp)) 0))
    (fun r => L.hasFDerivAt.comp_hasDerivAt r
      (state_deriv218 (W n s) (ε n) P Q K H cw sw 0 r))
  have est : ‖read218 p (a n) s B (L ∘ state214 (W n s) (ε n) P Q K H w 0)‖≤
      T*(C*((|e n|+|f n|)/Real.sqrt n)) := by
    apply b
    intro r hr
    have win := mul_nonneg (sub_nonneg.mpr hr.2) (Nat.cast_nonneg (α:=ℝ) n)
    constructor
    · apply same_bound218
      intro t c
      exact (le_div_iff₀' sn).mpr (((h η F hf x hx y hy K r hr 0 le_rfl win).1 t _ c).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
    · apply same_bound218
      intro t c
      exact (le_div_iff₀' sn).mpr (((j η F hf x hx y hy K r hr 0 le_rfl win).1 t _ c).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left est (by positivity : 0≤(n:ℝ)*ε n)).trans (le_trans (le_of_eq ?_) z)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

end
end SlabHeat3D.EulerSum
