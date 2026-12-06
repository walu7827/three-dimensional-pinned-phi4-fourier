import SlabHeat3D.Balance224Board
import SlabHeat3D.Balance224Limit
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
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

include scale hd aspect in
/-- R24 (224) with the same N and L as the readout bound (222).
The input constant is chosen before the cutoff, time weight and
auxiliary polynomial. The input polynomial stays fixed. -/
theorem physical224 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∃ C : ℝ,0≤C ∧ ∀ (y : ∀ n,X n l),inputs222 p a B g u l P₀ Q₀ y →
      ∀ (α δ : ℝ),0≤α → 0≤δ → ∀ (K : ℕ) (P Q : RealPoly211),
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) →
      ∃ N L : ℕ → ℝ,
        (∀ i,0≤N i ∧
          (α+damping214 l K i-ℓ*δ*((2*(l+i)+4:ℕ):ℝ))*N i^2+L i≤rhs224 (C*N 0) L i ∧
          0≤L i ∧ L i≤ℓ*sup224 p*((2*(l+i)+4:ℕ):ℝ)*N i^2) ∧
        Summable (fun i => weight222 l K ℓ δ i*N i) ∧
        limsup (target222 p a B l y w) atTop≤
          gradeCost220 B*Real.exp (α*B)*(∑' i,weight222 l K ℓ δ i*N i) := by
  obtain ⟨R,_,sz⟩ := seeds215 p a scale hd aspect hb g hg u l P₀ Q₀
  let C := seedCost224 B R (2*l+4) w
  refine ⟨C,Real.sqrt_nonneg _,?_⟩
  intro y hy α δ ap dp K P Q approx
  have size : ∀ᶠ n in atTop,layerSize (start214 (l:=l) (y n))≤R := by
    filter_upwards [hy,sz] with n input b
    obtain ⟨_,η,f,hf,x,hx,v⟩ := input
    obtain ⟨_,b⟩ := b
    exact b η f hf x hx (y n) v
  obtain ⟨φ,mono,_,N,L,h,sm,b⟩ := physical223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx
  refine ⟨N,L,?_,sm,b⟩
  intro i
  let Z := path222 p a l P Q K y w
  have src : Tendsto (fun n => rhs224 (C*norm222 B α (Z (φ n) 0))
      (fun q => transfer223 (root222 p a (φ n)) (ε (φ n)) B α
        (Z (φ n) q) (Z (φ n) (q+1))) i) atTop (𝓝 (rhs224 (C*N 0) L i)) := by
    cases i with
    | zero => exact (h 0).2.1.const_mul C
    | succ i => exact (h i).2.2.2.2
  refine ⟨(h i).1,?_⟩
  rw [mul_assoc ℓ δ]
  exact limit224 lp hb (scale.comp mono.tendsto_atTop) (h i).2.2.1 (h i).2.2.2.1 src
    (fun t tp => mono.tendsto_atTop.eventually
      (board224 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap approx size i t tp))

end
end SlabHeat3D.EulerSum
