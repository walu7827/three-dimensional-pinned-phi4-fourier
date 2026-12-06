import SlabHeat3D.Triple213Bound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))
variable {B : ℝ}
variable {k : ℕ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
local notation "Iₙ" => fun n => Site n (m n)
local notation "E" => fun n => (Iₙ n → ComplexSlots (J n) k)

include scale hd aspect in
/-- R24 (213), second assertion on the rows actually used in (218).
The size threshold works for every offset, either remaining component
and the whole bounded H¹ family. R is fixed before this threshold. -/
theorem marked_small213 (hb : 0<B) {L δ : ℝ} (lp : 0≤L) (hp : 0<δ) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,0<n ∧
      ∀ (y : Iₙ n → Iₙ n) (c : Bool) (x d : ℝ → E n),tails213 B L x d →
        ‖slabRead ν 1 (ε n) B (fun r => complexObservable p zero_le_one (a n) (W n s)
          (symSlots (mixedSlots (lagRow44 (W n s) false) (lagRow44 (W n s) c ∘ y) (x r))))‖<δ := by
  obtain ⟨e,C,ep,_,cp,decay⟩ := slab_position_decay p zero_le_one hd
  let K := √(26*(mixedCost44 ν C*(1/ν^2)^2))
  have t : Tendsto (fun R : ℝ => testCost213 B L k*(K/√R)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=K)).div_atTop Real.tendsto_sqrt_atTop).const_mul
      (testCost213 B L k)
  obtain ⟨R,hr,b⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (t.eventually (gt_mem_nhds (half_pos hp)))).exists
  have lim := rate_zero213 (coupling198 a scale) ν B (k+1) ((R*readingScale ν^3)^2*L)
  filter_upwards [aspect,fourth_boards p a scale,small199 (ν:=ν) a scale (k+4),
    (coupling198 a scale).eventually (ge_mem_nhds ep),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop R),
    lim.eventually (gt_mem_nhds (half_pos hp))] with n asp q sm ee rn u
  refine ⟨q.1,q.2,fun y c x d h => ?_⟩
  have v := marked_bound213 p (a n) q.1 y c q.2 hb (sm (k+4) (by simp)) lp h hr cp
    (fun r z => decay n (m n) asp _ (a n) ee q.1 r z.1 (by rw [one_mul]; exact z.2.trans rn))
  simp_rw [←grade_eq213 p (a n) q.1]
  exact v.trans_lt ((add_lt_add b u).trans_eq (add_halves δ))

end
end SlabHeat3D.EulerSum
