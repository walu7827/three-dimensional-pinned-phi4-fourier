import SlabHeat3D.Crossing232Physical
import SlabHeat3D.ClockFixedWindow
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

private theorem same232 (n M : ℕ) [NeZero M] {x y : ℝ} (e : x=y)
    (hx : 0≤x) (hy : 0≤y) (sx : 3*x<ν^4) (sy : 3*y<ν^4) (t : ℝ) :
    harmonicFlux233 (hartreeEnergyRoot n M p zero_le_one hx sx) (t/x^2)=
      harmonicFlux233 (hartreeEnergyRoot n M p zero_le_one hy sy) (t/y^2) := by
  subst y
  rfl

include scale hd aspect hl in
/-- R25 (232). Only the tail requires a well-defined Hartree chart. -/
theorem r25_232 {t : ℝ} (ht : 0<t) :
    Tendsto (fun n => H n t) atTop (𝓝 (free t)) := by
  let e := fun n => if 3*ε n<ν^4 then ε n else 0
  have h : ∀ n,0≤e n := by
    intro n
    unfold e
    split
    · exact a n
    · exact le_rfl
  have s : ∀ n,3*e n<ν^4 := by
    intro n
    unfold e
    split
    · assumption
    · rw [mul_zero]; positivity
  have q : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) := by
    apply scale.congr'
    filter_upwards [fourth_boards p a scale] with n h
    simp only [e,if_pos h.1]
  apply (physical232 p h s q (clock_transverse_growth hd m aspect) hl ht).congr'
  filter_upwards [fourth_boards p a scale] with n k
  rw [harmonicScaled233,dif_pos k.1]
  exact same232 p n (m n) (if_pos k.1) (h n) (a n) (s n) k.1 t

include a scale hd aspect hl in
theorem window233 (hu : 0<u) (hv : u<v) (hB : v≤ℓ*B) :
    TendstoUniformlyOn (fun n t => (V n t : ℂ)) driven atTop (Icc u v) :=
  r25_233_of_232 p a scale hd aspect hl hu hv hB
    (fun _ h => r25_232 p a scale hd aspect hl (hu.trans h.1))

end
end SlabHeat3D
