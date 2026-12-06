import SlabHeat3D.Tail200Input
import SlabHeat3D.Tail200Schedule
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

variable (hl : 0<ℓ) {α δ : ℝ}

include scale hd aspect

theorem face200 (ha : 0<α) (d : 0<δ) (hB : δ≤B) {r : ℝ} (hr : 0<r) :
    ∀ᶠ q in atTop,∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      Small200 p (a n) s B q r
        (fun η => faceAngularDensity n (α*ε n^2) δ B η • faceHessian (W n s) (η/n)) := by
  have hb := d.trans_le hB
  obtain ⟨H,k,t⟩ := board190_scale a scale
  obtain ⟨L,_,b⟩ := face190_clock scale ha d hB
  filter_upwards [signed_tail_small (L:=L) p hb hd k (by norm_num : (0:ℝ)≤(1/2)/2) hr]
    with q tail
  filter_upwards [t,aspect,tail,eventual_linear_gap200 p a scale hd aspect hb q] with n z ar u h
  intro s
  let x : InputBoard ν D H n (m n) := ⟨ar,ε n,a n,z,s⟩
  obtain ⟨c,eq⟩ := b n
  rw [←eq]
  exact face200_input p x c (h s) u

include hg hl in
theorem packet200 (hb : 0<B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (inv : MatchesTime ℓ B β) (u : FixedProduct (ℓ*B)) {r : ℝ} (hr : 0<r) :
    ∀ᶠ q in atTop,∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      Small200 p (a n) s B q r
        (fun η => β u η • productInput (W n s) (wrappedWindow g n) B η u) := by
  obtain ⟨H,k,t⟩ := board190_scale a scale
  obtain ⟨L,_,c,eq⟩ := packet190_clock hl hb.le β inv u
  let f := parityPolynomial u.poly
  obtain ⟨G,b⟩ := packet_symbol_bounded f.continuous
  filter_upwards [signed_tail_small (L:=L) p hb hd k (by positivity : 0≤B*|G|/2) hr]
    with q tail
  filter_upwards [t,aspect,tail,eventual_linear_gap200 p a scale hd aspect hb q,
    eventually_gt_atTop 0,wrapped_unit g hg] with n z ar v h hn unit
  intro s
  let x : InputBoard ν D H n (m n) := ⟨ar,ε n,a n,z,s⟩
  rw [←eq]
  exact bulk200_input p x c hn hb.le _ (abs_nonneg G)
    (packet_hessian_bound unit f.continuous (abs_nonneg G)
      (fun y hy => (b y hy).trans (le_abs_self G))) (h s) v

end
end SlabHeat3D.EulerSum
