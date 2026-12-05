import SlabHeat3D.BareQuartic
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

open ProbabilityTheory

/-- Spatial inversion on the periodic lattice, in both coordinate blocks. -/
def bareFlip : J ≃ J := Equiv.sumCongr (Equiv.neg I) (Equiv.neg I)

def bareParity (a : J) : ℝ := if packetMomentum a then -1 else 1

omit [NeZero M] in
theorem bare_flip_site (a : J) :
    packetSite (bareFlip a)= -packetSite a ∧ packetMomentum (bareFlip a)=packetMomentum a ∧
      bareParity (bareFlip a)=bareParity a ∧ bareParity a*bareParity a=1 := by
  cases a <;> simp [bareFlip,bareParity,packetSite,packetMomentum]

/-- Simultaneously reverse space and momentum, as required at s=0. -/
def bareJoint (z : Z) : Z := WithLp.toLp 2 (fun a => bareParity a*z (bareFlip a))

theorem bare_joint_law : MeasurePreserving (bareJoint (n:=n) (M:=M)) γ γ := by
  let A : Matrix J J ℝ := fun a b => if bareFlip a=b then bareParity a else 0
  have e : A*Aᵀ=1 := by
    ext a b
    simp only [Matrix.mul_apply,transpose_apply,A,ite_mul,zero_mul,sum_ite_eq,
      Matrix.one_apply,Equiv.apply_eq_iff_eq,mul_ite,mul_zero]
    by_cases h : a=b
    · subst b
      simp [(bare_flip_site a).2.2.2]
    · simp [h]
  have a : bareJoint=⇑(toEuclideanLin A) := by
    funext z
    change WithLp.toLp 2 _=WithLp.toLp 2 (A *ᵥ z.ofLp)
    congr 1
    funext i
    rw [mulVec,dotProduct]
    simp [A,ite_mul]
  rw [a]
  exact bare_orthogonal_law A e

/-- The inverse square root commutes with spatial inversion, using the
same finite character inversion and the even frequency as in (77). -/
theorem bare_inverse_flip (hν : 0<ν) (i j : I) : U⁻¹ (-i) (-j)=U⁻¹ i j := by
  let v := fun x : I => (U⁻¹ i x:ℂ)
  let w := fun x : I => (U⁻¹ (-i) (-x):ℂ)
  have a (l : I) (k : SlabGrid n M) :
      gridTransform (fun x => (U⁻¹ l x:ℂ)) k=
        (bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*slabChar k l := by
    have b := congrFun (bare_inverse_character hν k) l
    change (∑ x,(U⁻¹ l x:ℂ)*slabChar k x)=_ at b
    exact (sum_congr rfl fun x _ => mul_comm (slabChar k x) (U⁻¹ l x:ℂ)).trans b
  have b (k : SlabGrid n M) : gridTransform w k=gridTransform v k := by
    have e : gridTransform w k=gridTransform (fun x => (U⁻¹ (-i) x:ℂ)) (-k) := by
      rw [gridTransform,←Equiv.sum_comp (Equiv.neg I)]
      simp only [Equiv.neg_apply,w,neg_neg,gridTransform,bare_char_reverse]
    unfold v
    rw [e,a,a,bare_grid_reverse,reverse_frequency,bare_char_reverse,neg_neg]
  have h := bare_grid_inversion w j
  simp_rw [b] at h
  rw [bare_grid_inversion] at h
  have p : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  exact Complex.ofReal_injective (mul_left_cancel₀ p h).symm

theorem bare_variance_flip (hν : 0<ν) (i : I) : bareVariance ν (-i)=bareVariance ν i := by
  unfold bareVariance
  rw [←bare_root_square hν,Matrix.mul_inv_rev,Matrix.mul_apply,Matrix.mul_apply,
    ←Equiv.sum_comp (Equiv.neg I)]
  simp only [Equiv.neg_apply,bare_inverse_flip hν]

theorem bare_sample_flip (hν : 0<ν) (z : Z) (i : I) :
    (bareSample ν (bareJoint z)).1 i=(bareSample ν z).1 (-i) ∧
      (bareSample ν (bareJoint z)).2 i= -(bareSample ν z).2 (-i) := by
  constructor
  · change (∑ j,U⁻¹ i j*(1*z (.inl (-j))))=∑ j,U⁻¹ (-i) j*z (.inl j)
    conv_rhs => rw [←Equiv.sum_comp (Equiv.neg I)]
    simp only [Equiv.neg_apply,bare_inverse_flip hν,one_mul]
  · change (-1:ℝ)*z (.inr (-i))= -z (.inr (-i))
    ring

end
end SlabHeat3D
