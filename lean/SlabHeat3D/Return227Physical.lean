import SlabHeat3D.Return227Total
import SlabHeat3D.FrameEnvelope
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable (hl : 0<ℓ) {α δ : ℝ}

/-- Original middle-window loss. The zero extension is only on boards
outside the Hartree domain, which are eventually absent. -/
def loss227 (α δ B : ℝ) (n : ℕ) : ℂ :=
  if s : 3*ε n<ν^4 then
    middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (W n s) ν (ε n))
  else 0

include scale hd aspect hg hl in
theorem list227 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (tracks : ∀ u, TracksProduct (m:=m) p a hl g u (β u))
    (l : List (FixedProduct (ℓ*B))) (r : ℝ) (hr : 0<r) :
    ∀ᶠ n in atTop,dist (loss227 (m:=m) p a α δ B n) (prescribedBathGap p ℓ α δ B) <
      ‖prescribedTest p ℓ α δ B-fixedSum l‖*weakCost p ℓ B+r := by
  obtain ⟨low,e⟩ := return190 p a scale hd aspect g hg hl ha d hB β inv tracks l
  have high := sixth227 p a scale hd aspect g hg hl ha d hB β inv l
  have h : Tendsto (fun n : ℕ => ∫ t in Icc 0 (B*n),
      time190 (m:=m) p a g α δ B β l n t) atTop (𝓝 0) := by
    apply high.2.congr'
    filter_upwards [source190_exact (m:=m) p a scale g hl ha d hB β inv l] with n v
    exact v.2
  have z := ((prefactor128 a scale).mul (h.add low.2)).norm
  rw [add_zero,mul_zero,norm_zero] at z
  filter_upwards [fourth_boards p a scale,e _ (half_pos hr),
    z.eventually_lt_const (half_pos hr)] with n u v y
  have t := add_lt_add v y
  rw [add_assoc,add_halves] at t
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ t
  simp only [loss227,middle148Error,lower154,time190,dif_pos u.1]
  exact norm_le_norm_sub_add _ _

private theorem remove_list227 {H : Type*} [NormedAddCommGroup H] {x : H} {y : ℕ → H}
    (h : Tendsto y atTop (𝓝 x)) (c : ℝ) :
    Tendsto (fun j => ‖x-y j‖*c) atTop (𝓝 0) := by
  simpa only [sub_self,norm_zero,zero_mul] using ((tendsto_const_nhds (x:=x)).sub h).norm.mul_const c

include scale hd aspect hl in
/-- R24 (227) with no auxiliary envelope, test list or layer cutoff
among the hypotheses. Use the entire interval U=0 in (146), (154).
The tolerance on the adjoint approximation is taken last. -/
theorem r24_227 (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    Tendsto (loss227 (m:=m) p a α δ B) atTop (𝓝 (prescribedBathGap p ℓ α δ B)) := by
  obtain ⟨g,_,hg⟩ := frame_envelope_exists
  obtain ⟨β,inv,tracks⟩ := fixed_frequency_choice p a scale hl hd aspect g hg (d.le.trans hB)
  have t := remove_list227 (prescribed_lists_tendsto p ℓ α δ B) (weakCost p ℓ B)
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨j,hj⟩ := (t.eventually_lt_const (half_pos hr)).exists
  filter_upwards [list227 p a scale hd aspect g hg hl ha d hB β inv tracks
    (prescribedLists p ℓ α δ B j) _ (half_pos hr)] with n b
  exact b.trans ((add_lt_add_left hj (r/2)).trans_eq (add_halves r))

end
end SlabHeat3D.EulerSum
