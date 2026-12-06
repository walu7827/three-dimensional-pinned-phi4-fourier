import SlabHeat3D.Balance225Choice
import SlabHeat3D.Balance225Step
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
/-- R24 (225), with the original limsup on the left of (222).
The zero-layer bounds are fixed before K. The same periodic
approximation works for every layer and every admissible input. -/
theorem physical225 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (ap : 0<α) :
    let c := ℓ*sup224 p
    ∃ C : ℝ,0≤C ∧ ∀ K : ℕ,∃ δ : ℝ,0<δ ∧ δ≤1/((K:ℝ)+1)^2 ∧
      (∀ i,ℓ*δ*((2*(l+i)+4:ℕ):ℝ)≤(α+damping214 l K i)/2) ∧
      ∀ (y : ∀ n,X n l),inputs222 p a B g u l P₀ Q₀ y →
      ∃ N L : ℕ → ℝ,(∀ i,0≤N i ∧ 0≤L i) ∧
        (N 0≤2*C/α ∧ L 0≤C*(2*C/α)) ∧
        (∀ i,let d := α+damping214 l K (i+1)
             let j := ((2*(l+(i+1))+4:ℕ):ℝ)
             L (i+1)≤L i/(1+d/(2*(c*j))) ∧ N (i+1)^2≤2*L i/d) ∧
        Summable (fun i => weight222 l K ℓ δ i*N i) ∧
        limsup (target222 p a B l y w) atTop≤
          gradeCost220 B*Real.exp (α*B)*(∑' i,weight222 l K ℓ δ i*N i) := by
  intro c
  obtain ⟨C,cp,h⟩ := physical224 p a scale hd aspect lp hb g hg u l P₀ Q₀ w cw sw
  refine ⟨C,cp,fun K => ?_⟩
  obtain ⟨δ,dp,small,all⟩ := choice225 l K lp ap
  obtain ⟨P,Q,approx⟩ := periodic_approx211 p dp
  refine ⟨δ,dp,small,all,fun y hy => ?_⟩
  obtain ⟨N,L,b,sm,est⟩ := h y hy α δ ap.le dp.le K P Q approx
  have e (i) : (α+damping214 l K i)/2*N i^2+L i≤rhs224 (C*N 0) L i := by
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) _) (b i).2.1
    linarith only [all i]
  refine ⟨N,L,fun i => ⟨(b i).1,(b i).2.2.1⟩,
    initial225 ap cp (b 0).1 (b 0).2.2.1 ?_,fun i => ?_,sm,est⟩
  · simpa only [damping214,Nat.zero_le,if_true,add_zero,rhs224] using e 0
  · exact step225 (add_pos_of_pos_of_nonneg ap (damping_pos215 ..))
      (mul_pos (mul_pos lp (sup_pos224 p)) (by positivity)) (b (i+1)).2.2.1
      (e (i+1)) (b (i+1)).2.2.2

end
end SlabHeat3D.EulerSum
