import SlabHeat3D.Crossing233Scaled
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

include scale hd aspect hl in
/-- R24 (227) with α=1, restored to the actual two finite-time
temperature readings on a fixed kinetic interval. -/
theorem fixed_gap233 (hu : 0<u) (hB : u≤ℓ*B) :
    Tendsto (fun n => ∫ t in u..ℓ*B,weight233 t*(H n t-(V n t:ℂ))) atTop
      (𝓝 (∫ t in u..ℓ*B,weight233 t*(free t-driven t))) := by
  let F := fun n t => H n t-(V n t:ℂ)
  let δ := u/ℓ
  have d := div_pos hu hl
  have b : δ≤B := (div_le_iff₀ hl).mpr (by rwa [mul_comm] at hB)
  have e : δ*ℓ=u := div_mul_cancel₀ _ hl.ne'
  have g := r24_227 (m:=m) p a scale hd aspect hl zero_lt_one d b
  have z : prescribedBathGap p ℓ 1 δ B =
      ∫ t in u..ℓ*B,weight233 t*(free t-driven t) := by
    simp only [prescribedBathGap,bathWindowGap,one_mul,div_one,weight233,
      intervalIntegral.integral_of_le hB,show u/ℓ*ℓ=u from e,mul_comm B ℓ,δ]
  rw [show u/ℓ=δ from rfl,z] at g
  have l := scale.const_mul δ
  have r := scale.const_mul B
  rw [e] at l
  rw [mul_comm B ℓ] at r
  have h := move233 hu (hu.trans_le hB) l r (F:=F) (by
    filter_upwards [scaled233 (m:=m) p a scale hl] with n k
    refine ⟨k.1.1.sub (Complex.continuous_ofReal.comp_continuousOn k.2.1),?_⟩
    intro t ht
    have b' := k.2.2.1 t ht
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b'.1]
    linarith [k.1.2 t ht,b'.2])
  have w : Tendsto (fun n => ∫ t in δ*((n:ℝ)*ε n^2)..B*((n:ℝ)*ε n^2),weight233 t*F n t)
      atTop (𝓝 (∫ t in u..ℓ*B,weight233 t*(free t-driven t))) := by
    apply g.congr'
    filter_upwards [fourth_boards p a scale,positive152 a scale hl] with n k j
    simp only [loss227,dif_pos k.1,middleReading,one_mul,
      show ε n^2*(δ*n)=δ*((n:ℝ)*ε n^2) by ring,show ε n^2*(B*n)=B*((n:ℝ)*ε n^2) by ring]
    apply intervalIntegral.integral_congr
    intro t ht
    have x : (0:ℝ)<n := by exact_mod_cast k.2
    have q : 0<δ := d
    have y : 0<B := q.trans_le b
    have i : 0<t := (lt_min (by positivity : 0<δ*((n:ℝ)*ε n^2))
      (by positivity : 0<B*((n:ℝ)*ε n^2))).trans_le ht.1
    simp only [F,harmonicScaled233,dif_pos k.1,weight233,
      tent_gap233 (M:=m n) p (a n) k.1 k.2 (show 0<t/ε n^2 by positivity)]
  simpa only [sub_zero,sub_sub_cancel] using w.sub h

end
end SlabHeat3D
