import SlabHeat3D.Bulk205Integral
import SlabHeat3D.Bulk205Transfer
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
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale in
theorem drift_limit205 (η b : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),
      tensorEstimate201 (W n s) η x b →
        layerSize (leg194 ((energyDriftMatrix (W n s))ᵀ-(bareSpin ν)ᵀ) h x)<δ := by
  filter_upwards [transfer205 (m:=m) p a scale (drift_approx205 (R:=0)) η b hδ] with n v
  exact fun s => v s 0 ⟨le_rfl,le_rfl⟩

include scale hd aspect in
/-- First part of R23 (205). For every sufficiently large *fixed*
cutoff the original open integral can be compared on all (201) inputs
with the bare periodic short integral. No periodic late time appears. -/
theorem board_cut205 (hb : 0<B) (η b : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ R : ℝ in atTop,∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),
      tensorEstimate201 (W n s) η x b →
        layerSize (leg194 (localMatrix203 (W n s) B-periodicCut205 ν R) h x)<δ := by
  obtain ⟨C,cp,i,v⟩ := r22_kernel_decay (B:=B) p a scale hd aspect (by linarith)
  let f := fun t : ℝ => C*(1+t)^(-((7:ℝ)/6))
  have q (t : ℝ) (ht : 0<t) : 0≤f t := by unfold f; positivity
  have tail : Tendsto (fun R => (∫ t in Ioi R,f t)*b) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tail_limit205 i).mul_const b
  filter_upwards [eventually_ge_atTop 0,tail.eventually_lt_const (by positivity : 0<δ/12)] with R hr z
  let e := δ/12/(R+1)
  have ep : 0<e := by unfold e; positivity
  have time : Tendsto (fun n : ℕ => (B+1)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [v,time.eventually (eventually_ge_atTop R),
    transfer205 (m:=m) p a scale (kernel_approx205 (R:=R) p false) η b ep,
    transfer205 (m:=m) p a scale (return_approx205 (R:=R) p) η b ep] with n g t u w
  intro s k h x hx
  obtain ⟨_,_,d⟩ := g
  have a₀ := u s 0 ⟨le_rfl,hr⟩ k h x hx
  have a₁ := fun r h' => (w s r h' k h x hx).le
  refine (integrated205 p (a n) s hr t i q d h x hx.1 a₀.le a₁).trans_lt ?_
  have eq : e*(R+1)=δ/12 := div_mul_cancel₀ _ (by positivity)
  change (∫ t in Ioi R,f t)*b<δ/12 at z
  change 6*(e+(e*R+(∫ t in Ioi R,f t)*b))<δ
  linarith only [eq,z]

end
end SlabHeat3D.EulerSum
