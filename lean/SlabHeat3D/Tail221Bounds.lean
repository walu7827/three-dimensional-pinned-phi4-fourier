import SlabHeat3D.Tail221Board
import SlabHeat3D.Seed217Physical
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
/-- Uniform summability after (221). The two projected terms are
bounded separately and indexed by their actual input layer. -/
theorem bounds221 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∃ d : ℕ → ℝ,(∀ i,0≤d i) ∧ Summable d ∧
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ i≤last221 K n,
      let H := start214 (l:=l) y
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      ‖F (same221 p (a n) s B P Q K H w cw.continuous i)‖≤d i ∧
      ‖F (down221 p (a n) s B P Q K H w cw.continuous i)‖≤d i := by
  intro K
  obtain ⟨H,hp,h⟩ := board190_scale a scale
  have hp' := zero_le_one.trans hp
  obtain ⟨A,ap,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨c,cp,_,_,z⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨b,_,_,_,v⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (cw.continuous_deriv (by simp))
  let C := max c b
  have cp' : 0≤C := cp.trans (le_max_left ..)
  refine ⟨price221 l K ν B H A C,price_nonneg221 _ _ _ _ _ hp' ap,
    price_summable221 _ _ _ _ hp' ap cp',?_⟩
  filter_upwards [z,v,h,op,eventually_gt_atTop 0,degree_small221 l K |fullGradeExponent ν 1| H]
    with n z v h op hn small
  obtain ⟨s,z⟩ := z
  obtain ⟨_,v⟩ := v
  refine ⟨s,fun η f hf x hx y hy i hi => ?_⟩
  unfold last221 at hi
  apply board221 p (a n) s hn hb.le P Q K _ cw sw i hp' ap h (op s)
    (smaller221 (by omega) (a n) (small _ (a n) h))
  intro r hr f' hf'
  have nonneg := mul_nonneg (sub_nonneg.mpr hr.2) (Nat.cast_nonneg (α:=ℝ) n)
  have lift (t : ℝ) (le : t≤C) (X : SlotLevel n (m n) l i)
      (q : layerSize X≤Real.exp (t*((i:ℝ)+1)^6)*product215 l K i ∧
        reads215 (W n s) 0 X
          (Real.exp (t*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*delay193 0)) :
      layerSize X≤size221 l K C i ∧ reads215 (W n s) 0 X (pair221 l K C i) := by
    have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le
      (show 0≤((i:ℝ)+1)^6 by positivity))
    simp only [delay193,add_zero,Real.one_rpow,mul_one] at q
    exact ⟨q.1.trans (mul_le_mul_of_nonneg_right e (product_pos215 ..).le),
      reads215.mono q.2 (mul_le_mul_of_nonneg_right e
        (div_nonneg (product_pos215 ..).le (q_pos215 ..).le))⟩
  rcases hf' with rfl|rfl
  · exact lift c (le_max_left ..) _ ((z η f hf x hx y hy K r hr 0 le_rfl nonneg).2 i)
  · exact lift b (le_max_right ..) _ ((v η f hf x hx y hy K r hr 0 le_rfl nonneg).2 i)

end
end SlabHeat3D.EulerSum
