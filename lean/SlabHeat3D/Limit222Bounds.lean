import SlabHeat3D.Limit222Input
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

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
theorem bounds222 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (ap : 0≤α) :
    ∃ c : ℝ,0≤c ∧ ∀ i,∃ d : ℝ,∀ᶠ n in atTop,
      norm222 B α (path222 p a l P Q K y w n i)≤timeFactor218 B (2*(l+i)+4)*size221 l K c i ∧
      |loss222 ν ℓ B α (path222 p a l P Q K y w n i)|≤d := by
  obtain ⟨c,cp,h⟩ := states221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  obtain ⟨v,vp,op⟩ := symbol_bound206 (diagonal_cont206 p) (diagonal_real206 p)
  refine ⟨c,cp,fun i => ?_⟩
  let j := 2*(l+i)+4
  let d := size221 l K c i
  refine ⟨|ℓ| *(2*((Nat.factorial j:ℝ)*d*((j:ℝ)*(v*d))))*B,?_⟩
  filter_upwards [h,hy] with n b input
  obtain ⟨s,η,f,hf,x,hx,hy'⟩ := input
  obtain ⟨_,b⟩ := b
  let H := start214 (l:=l) (y n)
  let Z := state214 (W n s) (ε n) P Q K H w i
  have q : ∀ r ∈ Icc (0:ℝ) B,layerSize (Z r)≤d ∧ layerSize (deriv Z r)≤d := by
    intro r hr
    rw [show deriv Z r=_ from (state_deriv218 (W n s) (ε n) P Q K H cw sw i r).deriv]
    exact b η f hf x hx (y n) hy' K i r hr
  have dp : 0≤d := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  rw [path222,root_eq222 p a n s]
  exact ⟨norm_bound222 hb.le ap dp q,loss_bound222 (ℓ:=ℓ) p hb.le ap dp vp (op n (m n)) q⟩

end
end SlabHeat3D.EulerSum
