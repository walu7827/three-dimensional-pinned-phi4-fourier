import SlabHeat3D.Birth215Growth
import SlabHeat3D.Poly211Physical
import SlabHeat3D.Tower214Seed
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

private theorem input_size215 {n M l : ℕ} [NeZero M]
    (x : ComplexSlots (SlabCoord (Site n M)) (layerPred l+3)) :
    layerSize (start214 (l:=l) x)=layerSize x := by
  have e {d j : ℕ} (h : d=j) (y : ComplexSlots (SlabCoord (Site n M)) (d+2)) :
      layerSize (regrade214 h y)=layerSize y := by subst j; rfl
  exact e (layer_degree l) x

open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
theorem seeds215 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211) :
    ∃ H : ℝ,0≤H ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
        layerSize (start214 (l:=l) y)≤H := by
  obtain ⟨b,_,bp,_,t⟩ := inputs211 p a scale hd aspect hb g hg u l
  obtain ⟨C,cp,w⟩ := fixed_bound211 (m:=m) p a scale P₀ Q₀
  refine ⟨max b ((↑(layerPred l+3:ℕ):ℝ)*(C*b)),bp.trans (le_max_left _ _),?_⟩
  filter_upwards [t,w] with n h e
  obtain ⟨s,z⟩ := h
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  rw [input_size215]
  have q := ((z η).2 f hf x hx).1
  rcases hy with rfl|rfl
  · exact q.trans (le_max_left ..)
  refine le_trans ?_ (le_max_right ..)
  let A := board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ
  have v (i : Fin (layerPred l+3)) : layerSize (leg194 A i x)≤C*b :=
    (leg_size202 _ _ _).trans (mul_le_mul (e s) q (layer_size_nonneg _) cp)
  change layerSize (∑ i,leg194 A i x)≤_
  refine (sum_size198 _).trans ?_
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => v i)

end
end SlabHeat3D.EulerSum
