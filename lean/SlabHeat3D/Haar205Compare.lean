import SlabHeat3D.Haar205Mass
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
variable {K δ : ℝ}
local notation "Fn" => PacketPoint → ℂ
variable {f g : Fn}

private theorem cube_diff205 (a b : ℂ) :
    ‖a^3-b^3‖≤‖a-b‖*(2*(‖a‖^2+‖b‖^2)) := by
  rw [show a^3-b^3=(a-b)*(a^2+b^2+a*b) by ring,norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  refine (add_le_add_left (norm_add_le (a^2) (b^2)) _).trans ?_
  rw [norm_pow,norm_pow,norm_mul]
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem cube_error205 {ι : Type} (s : Finset ι) (χ a b : ι → ℂ)
    (u : ∀ i,‖χ i‖=1) (q : 0≤δ)
    (l : ∑ i ∈ s,‖a i‖^2≤K^2) (r : ∑ i ∈ s,‖b i‖^2≤K^2)
    (e : ∀ i,‖a i-b i‖≤δ) :
    ‖(∑ i ∈ s,χ i*a i^3)-(∑ i ∈ s,χ i*b i^3)‖≤δ*(4*K^2) := by
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s,δ*(2*(‖a i‖^2+‖b i‖^2)) := by
      refine sum_le_sum fun i _ => ?_
      rw [←mul_sub,norm_mul,u,one_mul]
      exact (cube_diff205 _ _).trans (mul_le_mul_of_nonneg_right (e i) (by positivity))
    _ ≤ _ := by
      rw [←mul_sum,←mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (by linarith only [l,r]) q

theorem haar_error205 (p : 0≤K) (q : 0≤δ)
    (c : Continuous (fun k : SlabWave => f (0,k))) (d : Continuous (fun k : SlabWave => g (0,k)))
    (a : ∀ k,‖f (0,k)‖≤K) (b : ∀ k,‖g (0,k)‖≤K)
    (e : ∀ k,‖f (0,k)-g (0,k)‖≤δ) (k : SlabWave) :
    ‖haarCube205 f k-haarCube205 g k‖≤δ*(4*K^2) := by
  have z (h) : localCoefficient f 0 h-localCoefficient g 0 h=localCoefficient (f-g) 0 h := by
    unfold localCoefficient
    have u : Continuous (fun k => conj (stepWave h k)) := by unfold stepWave; fun_prop
    have i : Integrable (fun k => f (0,k)*conj (stepWave h k)) waveLaw := bare_wave_integrable (c.mul u)
    have j : Integrable (fun k => g (0,k)*conj (stepWave h k)) waveLaw := bare_wave_integrable (d.mul u)
    rw [←integral_sub i j]
    simp only [Pi.sub_apply,sub_mul]
  apply le_of_tendsto (((cube_sum205 c p a k).hasSum.sub (cube_sum205 d p b k).hasSum).norm)
  filter_upwards with s
  rw [sum_sub_distrib]
  apply cube_error205 s _ _ _ (fun h => wave_unit205 h k) q (mass205 c p a s) (mass205 d p b s)
  intro h
  rw [z]
  exact coeff_bound205 (f:=f-g) (c.sub d) q e h

def finiteCube205 (f : Fn) (k : SlabGrid n M) :=
  ∑ z : Site n M,slabChar k (-z)*bareGridLine 0 f z ^ 3

theorem grid_error205 (q : 0≤δ)
    (a : ∀ k,‖f (0,k)‖≤K) (b : ∀ k,‖g (0,k)‖≤K)
    (e : ∀ k,‖f (0,k)-g (0,k)‖≤δ) (k : SlabGrid n M) :
    ‖finiteCube205 f k-finiteCube205 g k‖≤δ*(4*K^2) := by
  have u (z : Site n M) : ‖slabChar k (-z)‖=1 := by
    simp [slabChar,faceCharacter,ZMod.stdAddChar_apply]
  apply cube_error205 _ _ _ _ u q
  · simpa [bareGridBoard] using bare_grid_mass a (0 : Site n M)
  · simpa [bareGridBoard] using bare_grid_mass b (0 : Site n M)
  · intro z
    have h := (bare_grid_bounds (f:=f-g) (X:=0) q e).1 (0,z)
    simpa [bareGridBoard,bareGridLine,mul_sub,sum_sub_distrib,sub_div] using h

end
end SlabHeat3D.EulerSum
