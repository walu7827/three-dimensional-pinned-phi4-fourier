import SlabHeat3D.Limit222Bounds
import SlabHeat3D.Limit222Finite
import SlabHeat3D.Limit222Series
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
/-- R24 §6 (222). Use a single subsequence for the limsup and for the
weighted energies and losses at every fixed layer, as needed in §7. -/
theorem physical222 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (lp : 0<ℓ) (ap : 0≤α) (dp : 0≤δ)
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) :
    let z := target222 p a B l y w
    let Z := path222 p a l P Q K y w
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 (limsup z atTop)) ∧
      ∃ N L : ℕ → ℝ,(∀ i,0≤N i ∧
        Tendsto (fun n => norm222 B α (Z (φ n) i)) atTop (𝓝 (N i)) ∧
        Tendsto (fun n => mass222 B α (Z (φ n) i)) atTop (𝓝 (N i^2)) ∧
        Tendsto (fun n => loss222 ν ℓ B α (Z (φ n) i)) atTop (𝓝 (L i))) ∧
      Summable (fun i => weight222 l K ℓ δ i*N i) ∧
      limsup z atTop≤gradeCost220 B*Real.exp (α*B)*(∑' i,weight222 l K ℓ δ i*N i) := by
  intro z Z
  obtain ⟨c,cp,b⟩ := bounds222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy ap
  obtain ⟨φ,m',hz,N,L,h,sm,est⟩ := series222 (z:=z)
    (x:=fun n i => norm222 B α (Z n i)) (y:=fun n i => loss222 ν ℓ B α (Z n i))
    (fun _ => norm_nonneg _) (fun _ _ => Real.sqrt_nonneg _) (weight_nonneg222 l K lp.le dp)
    (mul_nonneg (show 0≤gradeCost220 B from Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (summable222 l K (B:=B) lp.le dp cp)
    (fun i => (b i).choose_spec.mono fun _ v => v.1)
    (fun i => ⟨(b i).choose,(b i).choose_spec.mono fun _ v => v.2⟩)
    (cut222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx)
  refine ⟨φ,m',hz,N,L,fun i => ⟨(h i).1,(h i).2.1,?_,(h i).2.2⟩,sm,est⟩
  simpa only [norm_sq222] using ((h i).2.1.pow 2)

end
end SlabHeat3D.EulerSum
