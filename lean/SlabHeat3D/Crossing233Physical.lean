import SlabHeat3D.Crossing233Fixed
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology EulerSum
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ) {u v B : ℝ}
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "V" => fun n t => flux233 n (m n) ν (ε n) (t/ε n^2)
local notation "H" => harmonicScaled233 (m:=m) p a
local notation "free" => bathAverage ν (freeExit ν ℓ)
local notation "driven" => bathAverage ν (drivenExit ν ℓ (drivenSourceField p ℓ B))

private theorem split233 {f g : ℝ → ℂ} {x y : ℝ} (h : x≤y)
    (c : ContinuousOn f (Icc x y)) (d : ContinuousOn g (Icc x y)) :
    (∫ t in x..y,weight233 t*(f t-g t))=
      (∫ t in x..y,weight233 t*f t)-∫ t in x..y,weight233 t*g t := by
  simp_rw [mul_sub]
  apply intervalIntegral.integral_sub
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact continuous_weight233.continuousOn.mul c
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact continuous_weight233.continuousOn.mul d

include scale hd aspect hl in
/-- R25 §3, the step from (232) to (233). Only (232) remains as
input. All weighted limits, endpoint estimates, compactness and the
positive-time continuity of the specified bath are proved above. -/
theorem r25_233_of_232 (hu : 0<u) (hv : u<v) (hB : v≤ℓ*B)
    (harm : ∀ t ∈ Ioc u (ℓ*B), Tendsto (fun n => H n t) atTop (𝓝 (free t))) :
    TendstoUniformlyOn (fun n t => (V n t : ℂ)) driven atTop (Icc u v) := by
  have uv := hv.trans_le hB
  have reg := scaled233 (m:=m) p a scale hl
  have baths := baths233 p hl B
  have sub : Icc u (ℓ*B) ⊆ Ioc 0 (ℓ*B) := fun _ h => ⟨hu.trans_le h.1,h.2⟩
  refine TendstoUniformlyOn.mono ?_ (Icc_subset_Icc_right hB)
  apply uniform233 (F:=V) hu uv (baths.2.mono sub)
  · filter_upwards [reg] with n k
    exact ⟨k.2.1.mono (sub.trans Set.Ioc_subset_Ioi_self),
      fun t ht => k.2.2.1 t (sub ht).1, fun s hs t ht => k.2.2.2 s (sub hs).1 t (sub ht).1⟩
  intro x hx
  have xx := hu.trans hx.1
  have sub' := (Icc_subset_Icc_left (b:=ℓ*B) hx.1.le).trans sub
  have loss := fixed_gap233 (m:=m) p a scale hd aspect hl xx hx.2.le
  rw [split233 hx.2.le (baths.1.mono sub') (baths.2.mono sub')] at loss
  have w := fixed233 (F:=H) (f:=free) xx hx.2.le
    (reg.mono fun n k => k.1) (fun t ht => harm t ⟨hx.1.trans ht.1,ht.2⟩)
  have z := w.sub loss
  rw [sub_sub_cancel] at z
  apply z.congr'
  filter_upwards [reg] with n k
  have st := sub'.trans Set.Ioc_subset_Ioi_self
  rw [split233 (g:=fun t => (V n t:ℂ)) hx.2.le (k.1.1.mono st) (Complex.continuous_ofReal.comp_continuousOn
    (k.2.1.mono st)),sub_sub_cancel]

end
end SlabHeat3D
