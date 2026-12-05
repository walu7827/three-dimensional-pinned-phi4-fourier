import SlabHeat3D.BareRayCollision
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

local notation "H" => Lp ℂ 2 waveLaw
variable {a b f : SlabWave → ℂ}

theorem bare_form_swap (p : 0<ν) (f g : SlabWave → ℂ) :
    regularCollisionForm ν p f g=regularCollisionForm ν p g f := by
  rw [bare_collision_form_eq,bare_collision_form_eq]
  simp_rw [mul_comm (bareCollisionSlot ν f _) (bareCollisionSlot ν g _)]

theorem bare_form_ae (p : 0<ν) (u : MemLp f 2 waveLaw) (v : MemLp a 2 waveLaw)
    (w : MemLp b 2 waveLaw) (e : a=ᵐ[waveLaw] b) :
    regularCollisionForm ν p f a=regularCollisionForm ν p f b := by
  obtain ⟨_,_,d⟩ := bare_form_bound p
  have z := d f (a-b) u (v.sub w)
  rw [MemLp.toLp_sub v w,v.toLp_congr w e,sub_self,norm_zero,mul_zero,bare_form_sub p u v w] at z
  exact sub_eq_zero.mp (norm_le_zero_iff.mp z)

private theorem form_add (p : 0<ν) (f a b : H) :
    regularCollisionForm ν p f (a+b : H)=regularCollisionForm ν p f a+regularCollisionForm ν p f b := by
  have u := Lp.memLp f
  have v := Lp.memLp a
  have w := Lp.memLp b
  rw [bare_form_ae p u (Lp.memLp _) (v.add w) (Lp.coeFn_add a b)]
  have e := bare_form_sub p u (v.add w) w
  rw [add_sub_cancel_right] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

private theorem form_smul (p : 0<ν) (f a : H) (c : ℂ) :
    regularCollisionForm ν p f (c • a : H)=c • regularCollisionForm ν p f a := by
  rw [bare_form_ae p (Lp.memLp f) (Lp.memLp _) ((Lp.memLp a).const_smul c) (Lp.coeFn_smul c a),
    bare_collision_form_eq,bare_collision_form_eq,smul_eq_mul]
  have e (k) : bareCollisionSlot ν (c • ⇑a) k=c*bareCollisionSlot ν a k := by
    simp only [bareCollisionSlot,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e,mul_left_comm (bareCollisionSlot ν f _) c]
  rw [integral_const_mul,mul_left_comm]

private def formMap (ν : ℝ) (p : 0<ν) : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f h : H => regularCollisionForm ν p f h)
    (fun f g h => by dsimp only; rw [bare_form_swap p _ h,form_add p,bare_form_swap p h f,bare_form_swap p h g])
    (fun c f h => by dsimp only; rw [bare_form_swap p _ h,form_smul p,bare_form_swap p h f])
    (form_add p) (fun c f h => form_smul p f h c)

def bareFormMap (ν : ℝ) (p : 0<ν) : H →L[ℂ] H →L[ℂ] ℂ :=
  (formMap ν p).mkContinuous₂ (bare_form_bound p).choose (fun f g => by
    have e := (bare_form_bound p).choose_spec.2 f g (Lp.memLp f) (Lp.memLp g)
    rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at e
    exact e)

theorem bare_form_map (p : 0<ν) (u : MemLp f 2 waveLaw) (v : MemLp a 2 waveLaw) :
    bareFormMap ν p (u.toLp _) (v.toLp _)=regularCollisionForm ν p a f := by
  change regularCollisionForm ν p (u.toLp _) (v.toLp _)=_
  rw [bare_form_ae p (Lp.memLp _) (Lp.memLp _) v v.coeFn_toLp,bare_form_swap]
  exact bare_form_ae p v (Lp.memLp _) u u.coeFn_toLp

end
end SlabHeat3D
