import SlabHeat3D.Harm219Board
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
/-- The pointwise form used for the face strips after R24 (219). -/
theorem point219 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K i : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ r ∈ Icc (0:ℝ) B,Real.sqrt n*layerSize (harmonicAction (W n s)
        (state214 (W n s) (ε n) P Q K (start214 (l:=l) y) w i r))≤A := by
  obtain ⟨H,_,seed⟩ := seeds215 p a scale hd aspect hb g hg u l P₀ Q₀
  obtain ⟨L,_,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨c,_,full⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨d,_,vel⟩ := first215 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (cw.continuous_deriv (by simp))
  obtain ⟨G,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cw.continuous.continuousOn (s:=Icc (0:ℝ) B))
  let b := |ℓ|+1
  have t : ∀ᶠ n : ℕ in atTop,(n:ℝ)*ε n^2≤b :=
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _))
  let D₀ := fun j : ℕ => Real.exp (c*((j:ℝ)+1)^6)*product215 l K j
  let E := fun j : ℕ => Real.exp (d*((j:ℝ)+1)^6)*product215 l K j
  let A := E i+damping214 l K i*D₀ i+forceCost219 ν b G H l D₀ i+
    b*(((2*(l+i)+4:ℕ):ℝ)*(L*D₀ i))
  refine ⟨|A|,abs_nonneg _,?_⟩
  filter_upwards [seed,op,full,vel,t,eventually_gt_atTop 0] with n z o f v bn hn
  obtain ⟨s,z⟩ := z
  obtain ⟨_,f⟩ := f
  obtain ⟨_,v⟩ := v
  refine ⟨s,?_⟩
  intro η F hf x hx y hy r hr
  exact (board219 p (a n) s P Q K (start214 (l:=l) y) hn bn (o s) cw sw (bound r hr)
    (z η F hf x hx y hy) (D:=D₀) (E:=E)
    (fun j => f η F hf x hx y hy K j r hr) (fun j => v η F hf x hx y hy K j r hr) i).trans
      (le_abs_self A)

end
end SlabHeat3D.EulerSum
