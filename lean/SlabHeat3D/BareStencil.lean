import SlabHeat3D.BarePeriodicRoot
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
def cycleAction (h : I) (v : I → ℂ) (x : I) :=
  (v x-v (x+h))+(v x-v (x-h))

theorem bare_stencil (ν : ℝ) (v : I → ℂ) (x : I) :
    (complexStiffness (barePeriodic ν n M) *ᵥ v) x=
      (ν:ℂ)^2*v x+(cycleAction (normalUnit n M) v x+
        cycleAction (yUnit n M) v x+cycleAction (zUnit n M) v x) := by
  have a (q : Field n M) := torus_hartree_stencil ν 1 0 0 q x
  simp only [mul_zero,zero_mul,add_zero,one_mul,cycleDifference,mulVec,dotProduct] at a
  rw [←Complex.ofReal_pow]
  apply Complex.ext
  · simpa only [complexStiffness,barePeriodic,mulVec,dotProduct,Matrix.map_apply,
      Complex.ofRealHom_eq_coe,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,cycleAction,Complex.add_re,Complex.sub_re]
      using a (fun i => (v i).re)
  · simpa only [complexStiffness,barePeriodic,mulVec,dotProduct,Matrix.map_apply,
      Complex.ofRealHom_eq_coe,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,cycleAction,Complex.add_im,Complex.sub_im]
      using a (fun i => (v i).im)

private theorem cycle_character (k : SlabGrid n M) (h x : I) (a : WaveCircle)
    (e : slabChar k (-h)=fourier 1 a) :
    cycleAction h (slabChar k) x=(2-2*((fourier 1 a).re:ℂ))*slabChar k x := by
  have c := slab_char_conj k (-h)
  rw [e,neg_neg] at c
  have t := Complex.add_conj (fourier 1 a)
  push_cast at t
  rw [cycleAction,sub_eq_add_neg x h,slab_char_add,slab_char_add,e,←c,←t]
  ring

/-- Each of the three cyclic differences has its actual grid frequency. -/
theorem bare_character (ν : ℝ) (k : SlabGrid n M) (x : I) :
    (complexStiffness (barePeriodic ν n M) *ᵥ slabChar k) x=
      ((limitingNormalMass ν (gridAngle k.2.1) (gridAngle k.2.2)+
        2-2*(fourier 1 (gridAngle k.1)).re:ℝ):ℂ)*slabChar k x := by
  have a : slabChar k (-(normalUnit n M))=fourier 1 (gridAngle k.1) := by
    rw [←grid_character]
    simp [slabChar,normalUnit,faceCharacter]
  have b : slabChar k (-(yUnit n M))=fourier 1 (gridAngle k.2.1) := by
    rw [←grid_character]
    simp [slabChar,yUnit,faceCharacter]
  have c : slabChar k (-(zUnit n M))=fourier 1 (gridAngle k.2.2) := by
    rw [←grid_character]
    simp [slabChar,zUnit,faceCharacter]
  rw [bare_stencil,cycle_character k _ x _ a,cycle_character k _ x _ b,cycle_character k _ x _ c]
  unfold limitingNormalMass
  push_cast
  ring

end
end SlabHeat3D
