import SlabHeat3D.HarmonicSlices
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

abbrev FrequencyTriple := ℤ × ℤ × ℤ
abbrev RealTriple := ℝ × ℝ × ℝ

def character3 (k : FrequencyTriple) (z : RealTriple) :=
  harmonic k.2.2 z.2.2*harmonic k.2.1 z.2.1*harmonic k.1 z.1

def realTrace (f : AngleTripleFn) (z : RealTriple) := f z.1 z.2.1 z.2.2

theorem character3_norm (k : FrequencyTriple) (z : RealTriple) : ‖character3 k z‖=1 := by
  simp only [character3,norm_mul,harmonic_norm,one_mul]

theorem character3_add (k l : FrequencyTriple) (z : RealTriple) :
    character3 (k+l) z=character3 k z*character3 l z := by
  have e (a b : ℤ) (t : ℝ) : harmonic (a+b) t=harmonic a t*harmonic b t := by
    simp only [harmonic,Int.cast_add,add_mul,Complex.exp_add]
  simp only [character3,Prod.fst_add,Prod.snd_add,e]; ring

theorem continuous_character3 (k : FrequencyTriple) : Continuous (character3 k) := by
  unfold character3 harmonic; fun_prop

namespace HarmonicRule
variable {r δ K : ℝ} (R : HarmonicRule r δ)

def cube := R.modes ×ˢ R.modes ×ˢ R.modes
def coeff3 (f : AngleTripleFn) (k : FrequencyTriple) := R.coefficient f k.1 k.2.1 k.2.2

theorem cube_mass (rp : 0<r) (kp : 0≤K) {f : AngleTripleFn} (hf : TripleStrip r K f) :
    (∑ k ∈ R.cube,‖R.coeff3 f k‖)≤K*spectralMass r^3 := by
  have wp := (spectral_mass_pos r).le
  simp only [cube,sum_product,coeff3]
  rw [show K*spectralMass r^3=K*spectralMass r*(spectralMass r*spectralMass r) by ring]
  apply R.weighted_sum kp (mul_nonneg wp wp)
  intro i hi
  rw [←mul_assoc]
  apply R.weighted_sum (mul_nonneg kp (R.nonneg i)) wp
  intro j hj
  have h := sum_le_sum (s:=R.modes) (fun _ hk => R.coefficient_bound rp kp hf hi hj hk)
  rw [←mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left R.mass
    (mul_nonneg (mul_nonneg kp (R.nonneg i)) (R.nonneg j)))

theorem cube_error (rp : 0<r) (dp : 0<δ) (kp : 0≤K) {f : AngleTripleFn}
    (hf : TripleStrip r K f) (z : RealTriple) :
    ‖realTrace f z-∑ k ∈ R.cube,R.coeff3 f k*character3 k z‖≤
      K*(δ+spectralMass r*(δ+spectralMass r*δ)) := by
  obtain ⟨t,x,y⟩ := z
  have re (v : ℝ) : |(v:ℂ).im|≤r := by simpa using rp.le
  have wp := spectral_mass_pos r
  let b := fun i j => ∑ k ∈ R.modes,R.coefficient f i j k*harmonic k y
  let a := fun i => ∑ j ∈ R.modes,b i j*harmonic j x
  have e : (∑ k ∈ R.cube,R.coeff3 f k*character3 k (t,x,y))=
      ∑ i ∈ R.modes,a i*harmonic i t := by
    simp only [cube,sum_product,coeff3,character3,a,b,sum_mul,mul_assoc]
  rw [e]
  apply R.expand kp (hf.first _ _ (re x) (re y)) t (by positivity) a
  intro i hi
  obtain ⟨u,v⟩ := R.slice_bounds rp kp hf hi
  have ip := mul_nonneg kp (R.nonneg i)
  apply R.expand ip (u y) x dp.le (b i)
  intro j hj
  exact (R.estimate (mul_nonneg ip (R.nonneg j)) (v j hj)).2 y
end HarmonicRule

/-- Uniform approximation on the real torus with bounded total coefficient
mass. The approximation tolerance does not enter the mass bound. -/
theorem bounded_amplitude_polynomials {r K : ℝ} (rp : 0<r) (kp : 0≤K)
    {f : AngleTripleFn} (hf : TripleStrip r K f) {η : ℝ} (ep : 0<η) :
    ∃ (S : Finset FrequencyTriple) (c : FrequencyTriple → ℂ),
      (∑ k ∈ S,‖c k‖)≤K*spectralMass r^3 ∧
      ∀ z,‖realTrace f z-∑ k ∈ S,c k*character3 k z‖≤η := by
  let D := K*(1+spectralMass r*(1+spectralMass r))
  have wp := spectral_mass_pos r
  have dp : 0≤D := by unfold D; positivity
  let δ := η/(D+1)
  have pos : 0<δ := by unfold δ; positivity
  obtain ⟨R⟩ := finite_harmonic_rule rp pos
  refine ⟨R.cube,R.coeff3 f,R.cube_mass rp kp hf,fun z => (R.cube_error rp pos kp hf z).trans ?_⟩
  have e := (le_div_iff₀ (by positivity : 0<D+1)).mp (le_refl (η/(D+1)))
  change δ*(D+1)≤η at e
  unfold D at e
  linarith only [e,pos]

end
end SlabHeat3D
