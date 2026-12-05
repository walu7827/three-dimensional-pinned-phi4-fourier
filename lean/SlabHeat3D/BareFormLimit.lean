import SlabHeat3D.BareFormBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

variable {h f g : SlabWave → ℂ}

theorem bare_form_sub (p : 0<ν) (u : MemLp h 2 waveLaw) (v : MemLp f 2 waveLaw)
    (w : MemLp g 2 waveLaw) :
    regularCollisionForm ν p h (f-g)=regularCollisionForm ν p h f-regularCollisionForm ν p h g := by
  obtain ⟨_,_,b⟩ := bare_collision_slot_l2 p
  obtain ⟨a,_⟩ := b h u
  obtain ⟨c,_⟩ := b f v
  obtain ⟨d,_⟩ := b g w
  have e (k) : bareCollisionSlot ν (f-g) k=bareCollisionSlot ν f k-bareCollisionSlot ν g k := by
    simp only [bareCollisionSlot,Pi.sub_apply,mul_sub,sum_sub_distrib]
  simp_rw [bare_collision_form_eq,e,mul_sub]
  rw [←mul_sub]
  exact congrArg ((9*(π:ℂ)/16)*·) (integral_sub (a.integrable_mul c) (a.integrable_mul d))

theorem bare_form_limit (p : 0<ν) (u : MemLp h 2 waveLaw) (v : MemLp f 2 waveLaw)
    {a : ℕ → SlabWave → ℂ} (w : ∀ n,MemLp (a n) 2 waveLaw)
    (t : Tendsto (fun n => (w n).toLp _) atTop (𝓝 (v.toLp _))) :
    Tendsto (fun n => regularCollisionForm ν p h (a n)) atTop (𝓝 (regularCollisionForm ν p h f)) := by
  obtain ⟨C,_,b⟩ := bare_form_bound p
  rw [←tendsto_sub_nhds_zero_iff,tendsto_zero_iff_norm_tendsto_zero]
  have z : Tendsto (fun n => C*‖u.toLp _‖*‖(w n).toLp _-v.toLp _‖) atTop (𝓝 0) := by
    simpa using ((t.sub (tendsto_const_nhds (x:=v.toLp _))).norm.const_mul (C*‖u.toLp _‖))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z
  rw [←bare_form_sub p u (w n) v]
  simpa only [MemLp.toLp_sub] using b h (a n-f) u ((w n).sub v)

end
end SlabHeat3D
