import SlabHeat3D.Sep194Box
import SlabHeat3D.Sep194Rows
namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)

local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

variable {A H : ∀ n : ℕ, 3*ε n<ν^4 →
  Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ}

include p a in
/-- First fix the two approximation radii, then let the board grow.
All layouts, shifts and remaining coordinates share the same error. -/
theorem transfer194 (ha : Local194 A) (hh : Local194 H) {t : ℝ} (ht : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ {k d : ℕ} (e : MarkLayout k d) (K : ComplexSlots (Jₙ n) k)
      (b : ℝ),0≤b → layerSize K≤b →
      (∀ (u v : Equiv.Perm (Iₙ n)) (i j : Bool),
        size193 ![u,v] (W n s) 0 e ![i,j] K≤(Real.sqrt n)⁻¹*b) →
      ∀ (u v : Equiv.Perm (Iₙ n)) (i j : Bool),
        cLength (test194 e (pick194 (A n s) i) (pick194 (H n s) j) u v K)/
          Real.sqrt (slabVolume n (m n))≤t*b := by
  obtain ⟨C,cp,h⟩ := rows194 p a ha
  obtain ⟨D,dp,g⟩ := rows194 p a hh
  let z := t/(2*(C+D+1))
  have zp : 0<z := by unfold z; positivity
  have small : z*D+C*z<t := by
    have eq : z*(2*(C+D+1))=t := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,zp,ht]
  obtain ⟨r,hr⟩ := h z zp
  obtain ⟨l,hl⟩ := g z zp
  let c := Real.sqrt (C^2*((box192 r).card*(2*(D^2*((box192 l).card*2)))))
  have limit : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have bound : ∀ᶠ n : ℕ in atTop,c*(Real.sqrt n)⁻¹+(z*D+C*z)≤t :=
    ((limit.inv_tendsto_atTop.const_mul c).add_const _).eventually_le_const
      (by simpa only [mul_zero,zero_add] using small)
  filter_upwards [hr,hl,bound] with n f q rate
  intro s k d e K b bp size read u v i j
  obtain ⟨L,nl,bl,_,cl,el⟩ := f s i
  obtain ⟨P,np,bq,cq,_,eq⟩ := q s j
  have vp : 0<Real.sqrt (slabVolume n (m n)) := Real.sqrt_pos.mpr slab_volume_pos
  have loc := box194 (W n s) e K nl np bl bq
    (show 0≤((Real.sqrt n)⁻¹*b)*Real.sqrt (slabVolume n (m n)) by positivity)
    (fun x y i j => (div_le_iff₀ vp).mp (read x y i j)) u v
  apply (div_le_iff₀ vp).mpr
  refine (replace194 e el eq cl cq u v K).trans
    ((add_le_add loc (mul_le_mul_of_nonneg_left ((div_le_iff₀ vp).mp size)
      (by positivity))).trans ?_)
  exact le_trans (le_of_eq (by unfold c; ring :
    _=(c*(Real.sqrt n)⁻¹+(z*D+C*z))*b*Real.sqrt (slabVolume n (m n))))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate bp) vp.le)

end
end SlabHeat3D.EulerSum
