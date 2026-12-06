import SlabHeat3D.Invar201Board
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

include scale hd aspect in
/-- One choice of constants and one size threshold works for all
frequencies. Only the tensor bound scales with the input. -/
theorem board201 (hb : 0<B) (j : ℕ) :
    ∃ K L : ℝ,0≤K ∧ 0≤L ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        dualEstimate201 (n:=n) (M:=m n) p (a n) s B η (layerPred j+2) L ∧
        ∀ f : Jₙ n → Jₙ n → ℂ,∀ b : ℝ,0≤b → PairBound f b →
          tensorEstimate201 (W n s) η
            (slabV195 (W n s) B (η/n) (halfSlots f) j).val (K*b) := by
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,hp,size⟩ := board190_scale a scale
  let k := layerPred j+2
  have tp : 0≤tensorCost201 ν B C j := by
    apply le_trans _ (le_max_right ..)
    have : 0≤threeCost ν C := Real.sqrt_nonneg _
    positivity
  have dp : 0≤dualCost201 ν B H k :=
    le_trans (show 0≤readCost196 B (k+1) from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (le_max_right ..)
  refine ⟨tensorCost201 ν B C j*Real.sqrt 2/2,dualCost201 ν B H k,by positivity,dp,?_⟩
  filter_upwards [fourth_boards p a scale,size,aspect,growing_coupling_small ep H,
    (coupling198 a scale).eventually_le_const zero_lt_one,small199 (ν:=ν) a scale k]
    with n q h ar small he sm
  let s := q.1
  refine ⟨s,fun η => ⟨dual201 p (a n) s q.2 hb.le (by unfold k; omega) hp he h sm η,?_⟩⟩
  intro f b bp bound
  have u := tensor201 p (a n) s q.2 hb cp.le
    (fun t ht => decay n (m n) ar _ (a n) (small _ h) s t ht.1 ht.2) (η/n) (halfSlots f) j
  have v : tensorCost201 ν B C j*layerSize (halfSlots f)≤tensorCost201 ν B C j*Real.sqrt 2/2*b :=
    (mul_le_mul_of_nonneg_left (pair_size201 bp bound) tp).trans_eq (by ring)
  exact ⟨u.1.trans v,u.2.trans (mul_le_mul_of_nonneg_left v (by positivity))⟩

end
end SlabHeat3D.EulerSum
