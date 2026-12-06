import SlabHeat3D.Triple218Decay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M l : ℕ} [NeZero M]
variable (U : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (P Q : RealPoly211) (K : ℕ)
variable (H : SlotLevel n M l 0) (g : ℝ → ℂ)
local notation "A" => drift214 U ε P Q
local notation "Z" => state214 U ε P Q K H g
local notation "F" => fun t : ℝ => NormedSpace.exp (t • A)

/-- Fixed time window in (218), with scalar damping removed. The full
matrix and the translated input are still present. -/
def short218 (i : ℕ) (T r : ℝ) : SlotLevel n M l i :=
  ∫ t in Icc (0:ℝ) T,newAction218 U (F t) (Z i (r-t/n))

section
variable {ν : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "L₀" => board211 P Q (energyDriftMatrix W)ᵀ

theorem short_board218 (hn : 0<n) {B b C Z₀ D L : ℝ} (bp : 0≤b) (hc : 0<C)
    (zp : 0≤Z₀) (dp : 0≤D) (scale : (n:ℝ)*ε^2≤b) (op : ‖L₀‖≤L)
    (decay : ∀ t ∈ Icc (0:ℝ) (B*n),positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t : ℝ,0≤t → ε^2*t≤b*B →
      outer215 W (NormedSpace.exp ((ε^2*t) • L₀)) 0 0 Z₀)
    (cg : Continuous g) (sw : tsupport g ⊆ Ioo 0 B) (i : ℕ)
    (size : ∀ r ∈ Icc (0:ℝ) B,layerSize (state214 W ε P Q K H g i r)≤D)
    {r T : ℝ} (hr : r ∈ Icc (0:ℝ) B) (tp : 0≤T) :
    layerSize (newIntegral218 W ε P Q K H g i r-short218 W ε P Q K H g i T r)≤
      13*newCost218 ν (b*B) L C Z₀ D (2*(l+i)+3)*
        (delay193 T+damping214 l K (i+1)/n*T) := by
  have np : 0<(n:ℝ) := by positivity
  have damp := damping_pos215 l K (i+1)
  let x := state214 W ε P Q K H g i
  let f := fun t => newAction218 W (NormedSpace.exp (t • drift214 W ε P Q)) (x (r-t/n))
  have cf : Continuous f := new_cont218 W _ ((state_cont214 W ε P Q K H cg i).comp (by fun_prop))
  have zero (t : ℝ) (ht : (n:ℝ)*r≤t) : f t=0 := by
    have past : r-t/n≤0 := sub_nonpos.mpr ((le_div_iff₀ np).mpr (by rwa [mul_comm]))
    unfold f x
    rw [past_zero214 W ε P Q K H g sw i past,new_zero218]
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) ((n:ℝ)*r)) :=
    (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ε)).trans (window215 scale hr)
  have q := cut_damping218 (mul_nonneg np.le hr.1) tp
    (div_nonneg damp np.le) (newCost_nonneg218 (ν:=ν) (b:=b*B) (L:=L) hc zp dp (2*(l+i)+3))
    cf zero (fun t ht => new_decay218 p a s P Q ht.1 (mul_nonneg bp (hr.1.trans hr.2)) hc zp
      (bound t ht) op (fun v hv => decay v ⟨hv.1,hv.2.trans (ht.2.trans
        (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hr.2 np.le))⟩)
      (outer t ht.1 (bound t ht)) _ (size _ (back215 hn hr ht)))
  simpa only [newIntegral218,short218,f,x,←neg_div,div_mul_eq_mul_div] using q

end

end
end SlabHeat3D.EulerSum
