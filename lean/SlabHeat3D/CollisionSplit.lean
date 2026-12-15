import SlabHeat3D.Loss208Diagonal
import SlabHeat3D.CollisionPositive

/-! # M3, Proposition pr:gap: diagonal multiplier plus cross terms

Paper (proof of Proposition pr:gap): "The diagonal terms now give a
continuous multiplier `m`. … For each cross term …"

The integrand `D_f D_g/∏Ω²` is the double sum `∑_{i,j}(w_i f_i)(w_j g_j)`.
The diagonal `i=j` gives `∫ f 2λ g` (Lemma le:lambda, `diagonal_loss208`);
the rest is the cross form.
-/

namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real

variable {ν : ℝ}

/-- The cross terms `i≠j` of the collision form. -/
def crossCollisionForm (ν : ℝ) (p : 0<ν) (f g : SlabWave → ℂ) :=
  (9*(π:ℂ)/16)*∫ k,∑ i,∑ j ∈ univ.erase i,(bareCollisionWeight ν i k*f (collisionWaves k i))*
    (bareCollisionWeight ν j k*g (collisionWaves k j)) ∂(regularResonance ν p : Measure FreeWaves)

theorem collision_integrand_split (f g : SlabWave → ℂ) (k : FreeWaves) :
    collisionDifference ν f k*collisionDifference ν g k/(∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2)=
      ∑ i,(bareCollisionWeight ν i k*f (collisionWaves k i))*(bareCollisionWeight ν i k*g (collisionWaves k i))+
      ∑ i,∑ j ∈ univ.erase i,(bareCollisionWeight ν i k*f (collisionWaves k i))*
        (bareCollisionWeight ν j k*g (collisionWaves k j)) := by
  rw [← sum_add_distrib]
  have e : ∀ i,(bareCollisionWeight ν i k*f (collisionWaves k i))*(bareCollisionWeight ν i k*g (collisionWaves k i))+
      ∑ j ∈ univ.erase i,(bareCollisionWeight ν i k*f (collisionWaves k i))*
        (bareCollisionWeight ν j k*g (collisionWaves k j))=
      ∑ j,(bareCollisionWeight ν i k*f (collisionWaves k i))*(bareCollisionWeight ν j k*g (collisionWaves k j)) :=
    fun i => add_sum_erase _ (fun j => (bareCollisionWeight ν i k*f (collisionWaves k i))*
      (bareCollisionWeight ν j k*g (collisionWaves k j))) (mem_univ i)
  simp_rw [e]
  rw [← sum_mul_sum,Finset.prod_pow]
  unfold collisionDifference bareCollisionWeight
  rw [sum_mul_sum,sum_mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem continuous_weight (p : 0<ν) (i : Fin 4) : Continuous (fun k => bareCollisionWeight ν i k) := by
  have c (j : Fin 4) : Continuous (fun k => (bareFrequency ν (0,collisionWaves k j):ℂ)) := by
    have o : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) := by
      unfold bareFrequency limitingNormalMass; fun_prop
    exact Complex.continuous_ofReal.comp (o.comp (collision_leg_cont j))
  unfold bareCollisionWeight
  refine ((continuous_const.mul (c i)).div (continuous_finset_prod _ fun j _ => c j) fun k => ?_)
  exact prod_ne_zero_iff.2 fun j _ => Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'

theorem integrable_of_cont {F : FreeWaves → ℂ} (hF : Continuous F) :
    Integrable F (regularResonance ν p : Measure FreeWaves) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The diagonal multiplier `2λ` plus the cross form.** -/
theorem collision_form_split (p : 0<ν) {f g : SlabWave → ℂ} (c : Continuous f) (d : Continuous g) :
    regularCollisionForm ν p f g=
      ∫ k,f k*(2*(EulerSum.loss208 ν k:ℂ)*g k) ∂waveLaw+crossCollisionForm ν p f g := by
  have term (i j : Fin 4) : Continuous (fun k => (bareCollisionWeight ν i k*f (collisionWaves k i))*
      (bareCollisionWeight ν j k*g (collisionWaves k j))) :=
    ((continuous_weight p i).mul (c.comp (collision_leg_cont i))).mul
      ((continuous_weight p j).mul (d.comp (collision_leg_cont j)))
  rw [← EulerSum.diagonal_loss208 p c d,crossCollisionForm,← mul_add,regularCollisionForm]
  congr 1
  simp_rw [collision_integrand_split]
  exact integral_add (integrable_of_cont (continuous_finset_sum _ fun i _ => term i i))
    (integrable_of_cont (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => term i j))

end
end SlabHeat3D
