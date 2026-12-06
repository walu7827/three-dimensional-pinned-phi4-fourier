import SlabHeat3D.Ret218Integral
import SlabHeat3D.Matrix197Decay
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

private theorem gap_limit218 {e : ℕ → ℝ} (small : Tendsto (fun n => e n^2) atTop (𝓝 0))
    (ν L b C : ℝ) (j : ℕ) {δ : ℝ} (dp : 0<δ) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,gapReturn218 ν L b C T (e n) j n≤δ := by
  have tail : Tendsto (fun T => ((j+1:ℕ):ℝ)*(C*b)*(13*delay193 T)) atTop (𝓝 0) := by
    simpa using (delay193_atTop.const_mul 13).const_mul (((j+1:ℕ):ℝ)*(C*b))
  filter_upwards [tail.eventually (gt_mem_nhds dp)] with T ht
  have z := (((small.mul_const T).const_mul (moveCost218 ν L b j)).add
    ((((error_limit202 0 T).mul_const b).const_mul C).const_mul ((j+1:ℕ):ℝ))).const_mul T
  have h : Tendsto (fun n => gapReturn218 ν L b C T (e n) j n) atTop
      (𝓝 (((j+1:ℕ):ℝ)*(C*b)*(13*delay193 T))) := by
    simpa [gapReturn218] using z.add_const (((j+1:ℕ):ℝ)*(C*b)*(13*delay193 T))
  exact h.eventually_le_const ht

include scale hd aspect in
/-- Take the cutoff first. The comparison is uniform on symmetric
inputs satisfying the two bounds supplied by (215) and (219). -/
theorem return_limit218 (hb : 0<B) (P Q : RealPoly211) (k : ℕ) (b : ℝ) {δ : ℝ} (dp : 0<δ) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      ∀ x : ComplexSlots (SlabCoord (Site n (m n))) (k+1),x ∈ symmetricTensors _ _ →
        tensorEstimate201 (W n s) 0 x b →
        layerSize (fixed218 (W n s) (ε n) P Q T x-slots203 x (baseReturn218 (W n s) B))≤δ := by
  obtain ⟨L,lp,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨C,cp,_,kernel⟩ := r22_kernel_decay (m:=m) p a scale hd aspect
    (show 0≤2*B+1 by positivity)
  have small : Tendsto (fun n => ε n^2) atTop (𝓝 0) := by
    refine (scale.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ)≠0)
  filter_upwards [gap_limit218 small ν L b C k dp,eventually_ge_atTop 0] with T gap tp
  have win : Tendsto (fun n : ℕ => (2*B+1)*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have short : ∀ᶠ n in atTop,ε n^2*T≤1 :=
    (small.mul_const T).eventually_le_const (by simp)
  filter_upwards [op,kernel,gap,short,win.eventually (eventually_ge_atTop T)] with n o h g z v
  obtain ⟨_,_,h⟩ := h
  intro s x sym hx
  refine (fixed_return218 p (a n) s P Q tp v z lp (o s) cp ?_ x sym hx).trans g
  intro t ht
  exact (h t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by norm_num : -((7:ℝ)/6)≤-(14/13))) cp)

end
end SlabHeat3D.EulerSum
