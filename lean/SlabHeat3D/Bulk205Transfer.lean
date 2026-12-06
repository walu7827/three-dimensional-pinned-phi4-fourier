import SlabHeat3D.Bulk205Compare
import SlabHeat3D.Bulk205Cut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))

variable {R : ℝ}
local notation "S" => Sample205 ν R

include scale in
/-- Use (204) only after fixing the approximation accuracy and hence
the band width. The compact-time supremum is inside the board limit. -/
theorem transfer205 {A F : ∀ u : S,Matrix (SlabCoord (Site u.n u.M)) (SlabCoord (Site u.n u.M)) ℝ}
    (q : Approx205 (comap (fun u : S => u.ε) (𝓝 0))
      (fun _ => phaseDepth205) (fun _ => phaseDepth205) A F)
    (η b : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) R)
      (k : ℕ) (h : Fin (k+1)) (x : ComplexSlots (J n) (k+1)),
      let u : S := ⟨n,m n,inferInstance,ε n,p,a n,s,t,ht⟩
      tensorEstimate201 (W n s) η x b → layerSize (leg194 (A u-F u) h x)<δ := by
  obtain ⟨C,cp,v⟩ := q.bound
  have c : Continuous (fun e : ℝ => (e+e)*b+(C+e+(C+e))*e) := by fun_prop
  have z := c.continuousAt (x:=0)
  have small := z.eventually (gt_mem_nhds (show (0+0)*b+(C+0+(C+0))*0<δ by simpa using hδ))
  obtain ⟨e,ep,budget⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ),0<e from self_mem_nhdsWithin).and
    (small.filter_mono nhdsWithin_le_nhds)).exists
  change 0<e at ep
  obtain ⟨d,w⟩ := q.approx e ep
  filter_upwards [(coupling198 a scale).eventually (eventually_comap.mp (v.and w)),
    uniform204 p η b d ep] with n g y
  intro s t ht k h x u hx
  obtain ⟨⟨c₁,c₂⟩,X,Y,r,f,j⟩ := g u rfl
  exact (cut205 r c₁ c₂ f j h x).trans_lt ((add_le_add
    (mul_le_mul_of_nonneg_left hx.1 (by positivity))
    (mul_le_mul_of_nonneg_left (y _ (a n) s k h x hx).le (by positivity))).trans_lt budget)

end
end SlabHeat3D.EulerSum
