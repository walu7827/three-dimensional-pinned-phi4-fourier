import SlabHeat3D.Crossing232Limit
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
local notation "V" => fun n t => flux233 n (m n) ν (ε n) (t/ε n^2)
local notation "H" => harmonicScaled233 (m:=m) p a
local notation "free" => bathAverage ν (freeExit ν ℓ)
local notation "driven" => bathAverage ν (drivenExit ν ℓ (drivenSourceField p ℓ B))

/-- The prescribed bath response of the driven Duhamel solution,
taken on the interval ending at the time of observation. -/
def crossingBath (p : 0<ν) (ℓ t : ℝ) :=
  bathAverage ν (drivenExit ν ℓ (drivenSourceField p ℓ (t/ℓ))) t

include a scale hd aspect hl in
/-- R25 (233), the crossing response (cross) for the original
anharmonic bath heat, locally uniformly on strictly positive times.
The right hand side is independent of the enclosing compact interval. -/
theorem r25_233 (hu : 0<u) (hv : u<v) :
    TendstoUniformlyOn (fun n t => (flux233 n (m n) ν (ε n) (t/ε n^2):ℂ))
      (crossingBath p ℓ) atTop (Icc u v) := by
  have endpt (t : ℝ) : t≤ℓ*(t/ℓ) := (mul_div_cancel₀ t hl.ne').symm.le
  have w := window233 p a scale hd aspect hl hu hv (endpt v)
  apply w.congr_right
  intro t ht
  have h := hu.trans_le ht.1
  exact tendsto_nhds_unique (w.tendsto_at ht)
    ((window233 p a scale hd aspect hl (half_pos h) (half_lt_self h) (endpt t)).tendsto_at
      (right_mem_Icc.mpr (half_lt_self h).le))

end
end SlabHeat3D
