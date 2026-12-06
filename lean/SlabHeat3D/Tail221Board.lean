import SlabHeat3D.Tail221Frame
import SlabHeat3D.Tail221Price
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

variable {n M k l : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable {B : ℝ}
local notation "F" => slabRead (n:=n) (M:=M) ν 1 ε B

local notation "G" => gibbs n M ν 1 ε
local notation "Y" => Lp ℂ 2 G
local notation "V" => slabVolume n M
local notation "L" => generatorMap213 (M:=M) p a s
local notation "D" => (energyDriftMatrix W)ᵀ

theorem board221 (hn : 0<n) (hb : 0≤B) (P Q : RealPoly211) (K : ℕ)
    (y : SlotLevel n M l 0) {w : ℝ → ℂ} (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B)
    (i : ℕ) {H A c : ℝ} (hp : 0≤H) (ap : 0≤A) (scale : ε*Real.sqrt n≤H)
    (op : ‖board211 P Q D‖≤A)
    (small : ε*Real.exp (fullGradeExponent ν 1*(((2*(l+i)+4:ℕ):ℝ)+1)^4)≤1/10)
    (q : ∀ r ∈ Icc (0:ℝ) B,∀ f,f=w ∨ f=deriv w →
      let x := state214 W ε P Q K y f i r
      layerSize x≤size221 l K c i ∧ reads215 W 0 x (pair221 l K c i)) :
    ‖F (same221 p a s B P Q K y w cw.continuous i)‖≤price221 l K ν B H A c i ∧
    ‖F (down221 p a s B P Q K y w cw.continuous i)‖≤price221 l K ν B H A c i := by
  have := product_pos215 l K i
  have := q_pos215 l K i
  have := damping_pos215 l K i
  have vp : 0≤size221 l K c i := by unfold size221; positivity
  have bp : 0≤pair221 l K c i := by unfold pair221; positivity
  let d := cost221 ν H A (damping214 l K i) (pair221 l K c i) (size221 l K c i) (2*(l+i))
  have dp : 0≤d := by unfold d cost221; positivity
  have t (r) (hr : r ∈ Icc (0:ℝ) B) (f) (hf : f=w ∨ f=deriv w) :=
    block_cost221 (k:=2*(l+i)) p a s hn small P Q scale op (damping_pos215 l K i) bp vp _
      (q r hr f hf).2 (q r hr f hf).1
  have dx := state_deriv218 W ε P Q K y cw sw i
  have cv := state_cont214 W ε P Q K y (cw.continuous_deriv (by simp)) i
  have b (A : SlotLevel n M l i →L[ℝ] Y)
      (h : ∀ r ∈ Icc (0:ℝ) B,∀ f,f=w ∨ f=deriv w →
        ‖A (state214 W ε P Q K y f i r)‖/Real.sqrt V≤d) :
      ‖F (A ∘ state214 W ε P Q K y w i)‖≤clockCost220 B*d :=
    clock_bound220 p a hn hb (A.continuous.comp cv)
      (fun r => A.hasFDerivAt.comp_hasDerivAt r (dx r)) dp
      (fun r hr => ⟨h r hr _ (Or.inl rfl),h r hr _ (Or.inr rfl)⟩)
  rw [same_eq221,down_eq221]
  exact ⟨b _ (fun r hr f hf => (t r hr f hf).1),b _ (fun r hr f hf => (t r hr f hf).2)⟩

end
end SlabHeat3D.EulerSum
