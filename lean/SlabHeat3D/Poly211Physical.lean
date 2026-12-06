import SlabHeat3D.Poly211Inputs
import SlabHeat3D.Poly211Transfer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
open scoped SchwartzMap FourierTransform
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale in
/-- At fixed P the open polynomial has a uniform operator bound.
No uniformity in its approximation tolerance is used. -/
theorem fixed_bound211 (P Q : RealPoly211) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      ‖board211 P Q (energyDriftMatrix (W n s))ᵀ‖≤C := by
  obtain ⟨C,h,t⟩ := (board_approx211 (ν:=ν) P Q).bound
  refine ⟨C,h,?_⟩
  filter_upwards [(coupling198 a scale).eventually (eventually_comap.mp t)] with n q s
  exact (q (⟨n,m n,inferInstance,ε n,p,a n,s,0,le_rfl,le_rfl⟩ : Sample205 ν 0) rfl).1

include scale hd aspect in
/-- R24 §1, before (212). On the two original inputs, with either last
weight, replace the optional sum of D over the legs by a fixed polynomial
in the transposed open generator and the transverse cosine shifts.
Both the tensor error and the actual source pairing error are small. -/
theorem physical_approx211 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (j : ℕ) {δ : ℝ} (h : 0<δ) :
    ∃ P Q : RealPoly211,
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) ∧
      (∃ K : ℝ,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        ∀ f,f=faceHessian (W n s) (η/n) ∨
          f=productInput (W n s) (wrappedWindow g n) B η u →
        ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) j).val ∨
          x=phaseV211 (W n s) B (η/n) (halfSlots f) j →
        layerSize x≤K ∧ layerSize (slots203 x
          (board211 P Q (energyDriftMatrix (W n s))ᵀ))≤K) ∧
      ∀ η : ℝ,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ∀ f,f=faceHessian (W n s) (η/n) ∨
          f=productInput (W n s) (wrappedWindow g n) B η u →
        ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) j).val ∨
          x=phaseV211 (W n s) B (η/n) (halfSlots f) j →
        let Y := slots203 x (D206 ν)
        let Z := slots203 x (board211 P Q (energyDriftMatrix (W n s))ᵀ)
        layerSize (Y-Z)<δ ∧
        ‖bracket196 p (a n) s B η Y-bracket196 p (a n) s B η Z‖<δ := by
  obtain ⟨b,L,_,lp,t⟩ := inputs211 p a scale hd aspect hb g hg u j
  obtain ⟨P,Q,v,r⟩ := replace211 (m:=m) p a scale hb (layerPred j+2) (b:=b) lp h
  refine ⟨P,Q,v,?_,fun η => ?_⟩
  · obtain ⟨C,cp,w⟩ := fixed_bound211 (m:=m) p a scale P Q
    refine ⟨max b ((↑(layerPred j+3:ℕ):ℝ)*(C*b)),?_⟩
    filter_upwards [t,w] with n q e
    obtain ⟨s,y⟩ := q
    refine ⟨s,fun η f hf x hx => ?_⟩
    have a₀ := ((y η).2 f hf x hx).1
    refine ⟨a₀.trans (le_max_left ..),le_trans ?_ (le_max_right ..)⟩
    let A := board211 P Q (energyDriftMatrix (W n s))ᵀ
    have u₀ (i : Fin (layerPred j+3)) : layerSize (leg194 A i x)≤C*b :=
      (leg_size202 _ _ _).trans (mul_le_mul (e s) a₀ (layer_size_nonneg _) cp)
    change layerSize (∑ i,leg194 A i x)≤_
    refine (sum_size198 _).trans ?_
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun i _ => u₀ i)
  · filter_upwards [t,r η] with n q e
    obtain ⟨s,y⟩ := q
    exact ⟨s,fun f hf x hx => e s x ((y η).2 f hf x hx) (y η).1⟩

end
end SlabHeat3D.EulerSum
