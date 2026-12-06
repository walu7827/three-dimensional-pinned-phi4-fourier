import SlabHeat3D.Transfer223Limit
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
/-- Substitute the integrated (223) on the common subsequence from (222).
The source of layer i+1 has precisely the limit L i used for layer i. -/
theorem physical223 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
        Tendsto (fun n => loss222 ν ℓ B α (Z (φ n) i)) atTop (𝓝 (L i)) ∧
        Tendsto (fun n => transfer223 (root222 p a (φ n)) (ε (φ n)) B α
          (Z (φ n) i) (Z (φ n) (i+1))) atTop (𝓝 (L i))) ∧
      Summable (fun i => weight222 l K ℓ δ i*N i) ∧
      limsup z atTop≤gradeCost220 B*Real.exp (α*B)*(∑' i,weight222 l K ℓ δ i*N i) := by
  intro z Z
  obtain ⟨φ,mono,hz,N,L,h,sm,b⟩ := physical222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx
  refine ⟨φ,mono,hz,N,L,?_,sm,b⟩
  intro i
  obtain ⟨np,q,mass,loss⟩ := h i
  refine ⟨np,q,mass,loss,?_⟩
  have e := (limit223 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap i).comp mono.tendsto_atTop
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using e.add loss

end
end SlabHeat3D.EulerSum
