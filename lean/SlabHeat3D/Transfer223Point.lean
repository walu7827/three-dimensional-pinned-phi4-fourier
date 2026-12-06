import SlabHeat3D.Transfer223Scale
import SlabHeat3D.Transfer223Descent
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

def row223 {n M k : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (ε ν ℓ B t : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) (k+1))
    (y : ComplexSlots (SlabCoord (Site n M)) (k+3)) : Prop :=
  agrees223 ((n:ℝ)*ε^2) ℓ t ((n:ℝ)*ε*energy220 y (complexRaise U⁻¹ x))
    (energy220 x (slots203 x (ret218 U B))) (energy220 x (slots203 x (lossBoard220 ν)))

include scale hd aspect in
theorem point223 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (lp : 0<ℓ) (i : ℕ) {t : ℝ} (tp : 0<t) :
    ∀ᶠ n in atTop,∀ r ∈ Icc (0:ℝ) B,
      row223 (root222 p a n) (ε n) ν ℓ B t
        (path222 p a l P Q K y w n i r) (path222 p a l P Q K y w n (i+1) r) := by
  obtain ⟨c,_,sz⟩ := states221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw
  obtain ⟨G,gp,op⟩ := return_norm218 p a scale hd aspect hb
  let j := 2*(l+i)+4
  let C := size221 l K c i
  have cp : 0≤C := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  let A := (j.factorial:ℝ)*C
  have ap : 0≤A := by unfold A; positivity
  obtain ⟨d,dp,small⟩ := budget223 scale lp ap (A*((j:ℝ)*(G*C))) tp
  filter_upwards [hy,sz,op,small,descent223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy i dp,
    third220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i d dp]
    with n input sz op sm down realPart
  obtain ⟨s,η,f,hf,x,hx,hy'⟩ := input
  obtain ⟨_,sz⟩ := sz
  obtain ⟨_,realPart⟩ := realPart
  have seed := seed_sym214 (W n s) B (η/n) (halfSlots f) P₀ Q₀ hx hy'
  have sym := state_sym214 (W n s) (ε n) P Q K (start214 (l:=l) (y n)) w cw.continuous seed
  simp only [path222,root_eq222 p a n s] at down ⊢
  intro r hr
  exact pair223 (W n s) (a n) (sym i r) (sym (i+1) r) dp.le cp gp
    (sz η f hf x hx (y n) hy' K i r hr).1 (op s) (down r hr)
    (realPart η f hf x hx (y n) hy' r hr _ (Or.inl rfl)) sm

end
end SlabHeat3D.EulerSum
