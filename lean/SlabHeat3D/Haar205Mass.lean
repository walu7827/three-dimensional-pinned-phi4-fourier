import SlabHeat3D.Bulk205Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν K : ℝ}
local notation "Fn" => PacketPoint → ℂ
variable {f : Fn}

/-- The displacement is indexed by the negative of x in R23, so that the
outer character has the positive sign and the inner one is conjugated. -/
def haarCube205 (f : Fn) (k : SlabWave) :=
  ∑' h : RelativeStep, stepWave h k * localCoefficient f 0 h ^ 3

def h205 (ν t : ℝ) := haarCube205 (link205 ν t)

theorem wave_unit205 (h : RelativeStep) (k : SlabWave) : ‖stepWave h k‖=1 := by
  simp [stepWave]

theorem mass205 (c : Continuous (fun k : SlabWave => f (0,k))) (p : 0≤K)
    (b : ∀ k,‖f (0,k)‖≤K) (s : Finset RelativeStep) :
    ∑ h ∈ s,‖localCoefficient f 0 h‖^2 ≤ K^2 := by
  exact (Real.sqrt_le_iff.mp (bare_l2_square (f:=f) (bare_l2_bounded c p b) s)).2

theorem coeff_bound205 (c : Continuous (fun k : SlabWave => f (0,k))) (p : 0≤K)
    (b : ∀ k,‖f (0,k)‖≤K) (h : RelativeStep) : ‖localCoefficient f 0 h‖≤K := by
  apply le_of_sq_le_sq _ p
  simpa using mass205 c p b {h}

theorem cube_sum205 (c : Continuous (fun k : SlabWave => f (0,k))) (p : 0≤K)
    (b : ∀ k,‖f (0,k)‖≤K) (k : SlabWave) :
    Summable (fun h => stepWave h k * localCoefficient f 0 h ^ 3) := by
  apply Summable.of_norm
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c:=K*K^2)
  intro s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass205 c p b s) p)
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [norm_mul,wave_unit205,one_mul,norm_pow,show (3:ℕ)=2+1 from rfl,pow_succ']
  exact mul_le_mul_of_nonneg_right (coeff_bound205 c p b h) (sq_nonneg _)

theorem link_cont205 (p : 0<ν) :
    Continuous (fun x : ℝ × SlabWave => link205 ν x.1 (0,x.2)) := by
  simp_rw [link_cos205 p]
  have a : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) := by
    unfold bareFrequency limitingNormalMass
    fun_prop
  exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_fst.mul (a.comp continuous_snd)))).div
    ((Complex.continuous_ofReal.comp (a.comp continuous_snd)).pow 2) (fun x =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,x.2)).ne'))

theorem link_bound205 (p : 0<ν) (t : ℝ) (k : SlabWave) :
    ‖link205 ν t (0,k)‖≤1/ν^2 := by
  have a (x : WaveCircle) : (fourier 1 x).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have u : ν^2≤bareFrequency ν (0,k)^2 := by
    rw [bare_frequency_square p]
    simp only [limitingNormalMass]
    linarith only [a k.1,a k.2.1,a k.2.2]
  rw [link_cos205 p,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (bare_frequency_pos p _)]
  exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) u

/-- R23 before (205). Apply (35) to one factor and Parseval to the other
two. The constant is uniform in the sampled wave and cutoff. -/
theorem h_decay205 (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0≤t → ∀ k,‖h205 ν t k‖≤C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨D,d,a⟩ := bare_position_decay p
  let K := 1/ν^2
  have q : 0<K := by unfold K; positivity
  refine ⟨D*K^2,by positivity,fun t ht k => ?_⟩
  have c := (link_cont205 p).curry_right (x:=t)
  have l := cube_sum205 (f:=link205 ν t) c q.le (link_bound205 p t) k
  apply le_of_tendsto l.hasSum.norm
  filter_upwards with s
  rw [neg_div,Real.rpow_neg (by linarith : 0≤1+t),←div_eq_mul_inv]
  apply (le_div_iff₀' (dispersion_weight_pos ht)).mpr
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (dispersion_weight_pos ht).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mass205 (f:=link205 ν t) c q.le (link_bound205 p t) s) d.le)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [norm_mul,wave_unit205,one_mul,norm_pow,show (3:ℕ)=2+1 from rfl,pow_succ',←mul_assoc]
  exact mul_le_mul_of_nonneg_right (a t ht 0 h) (sq_nonneg _)

end
end SlabHeat3D.EulerSum
