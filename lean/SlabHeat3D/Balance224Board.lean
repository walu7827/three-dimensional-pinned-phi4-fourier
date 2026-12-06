import SlabHeat3D.Balance224Stage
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
theorem board224 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (lp : 0<ℓ) (ap : 0≤α)
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ)
    {R : ℝ} (size : ∀ᶠ n in atTop,layerSize (start214 (l:=l) (y n))≤R)
    (i : ℕ) (t : ℝ) (tp : 0<t) :
    ∀ᶠ n : ℕ in atTop,
      let b := (n:ℝ)*ε n^2
      let j := ((2*(l+i)+4:ℕ):ℝ)
      let Z := path222 p a l P Q K y w n
      ((α+damping214 l K i-b*(δ*j))*mass222 B α (Z i)+b/ℓ*loss222 ν ℓ B α (Z i)≤
        rhs224 (seedCost224 B R (2*l+4) w*norm222 B α (Z 0))
          (fun q => transfer223 (root222 p a n) (ε n) B α (Z q) (Z (q+1))) i+2*b*t*B) ∧
      0≤loss222 ν ℓ B α (Z i) ∧
      loss222 ν ℓ B α (Z i)≤ℓ*sup224 p*j*mass222 B α (Z i) := by
  filter_upwards [hy,size,eventually_gt_atTop 0,
    fourth220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw approx K i t tp]
    with n input sz hn h
  obtain ⟨s,η,f,hf,x,hx,hy'⟩ := input
  obtain ⟨_,h⟩ := h
  have c {v : ℝ → ℂ} (cv : Continuous v) := state_cont214 (W n s) (ε n) P Q K (start214 (l:=l) (y n)) cv
  have cd := path_deriv223 p a l P Q K y w cw sw n i
  simp only [path222,root_eq222 p a n s] at cd ⊢
  rw [←mul_assoc ((n:ℝ)*ε n^2) δ]
  refine ⟨stage224 p (a n) s P Q K (start214 (l:=l) (y n)) w cw sw hn hb.le lp ap
    tp.le i (h η f hf x hx (y n) hy') sz,loss224 p lp.le (c cw.continuous i) ?_⟩
  rw [cd]
  exact c (cw.continuous_deriv (by simp)) i

end
end SlabHeat3D.EulerSum
