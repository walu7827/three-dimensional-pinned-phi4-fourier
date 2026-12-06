import SlabHeat3D.MeanWeights
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "wₙ" => wrappedWindow g

include scale hl in
theorem reads151_of_translates (hm : Tendsto m atTop atTop) {A : ∀ n,ℝ → Sqₙ n}
    (u : ∃ d : ℝ,0≤d ∧ ∀ᶠ n in atTop,∀ η,PairBound (A n η) d)
    (v : ∀ η,∃ d,translates44 (fun n => A n η) d) :
    Reads151 W ν ε B A := by
  obtain ⟨_,r⟩ := mixed44_exchange p a s scale hl hm
  refine ⟨u,fun η => ?_⟩
  obtain ⟨_,t⟩ := v η
  exact transfer44_limit p a s scale hm (transfer44_inverse p a s scale) t.move r B

include scale hl in
theorem face151 (hm : Tendsto m atTop atTop) :
    Reads151 W ν ε B (fun n η => Matrix.of (faceHessian (W n) (η/n))) :=
  reads151_of_translates p a s scale hl hm
    ⟨1/2,by norm_num,Eventually.of_forall fun n η => face_hessian_bound p zero_le_one (a n) (s n) _⟩
    (fun η => ⟨3,transfer44_face p a s scale hl hm η⟩)

include scale hl hd aspect hg in
theorem packet151 (hb : 0≤B) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    Reads151 W ν ε B (fun n η => Matrix.of
      (bulkHessian (W n) (packetHessian (wₙ n) f) B (η/n))) := by
  obtain ⟨d,k,b,_⟩ := smooth_bulk_tail p hd hb ε m a scale aspect g hg f hf
  obtain ⟨r,z⟩ := transfer44_bulk p a s scale hd hb aspect g hg f hf
  apply reads151_of_translates p a s scale hl (clock_transverse_growth hd m aspect) _
    (fun η => ⟨r,z η⟩)
  refine ⟨d,k,?_⟩
  filter_upwards [b] with n h
  exact fun η => row_frame_pair (frame44_op (h.choose_spec η))

end
end SlabHeat3D.EulerSum
