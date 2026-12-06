import SlabHeat3D.ScalarImageBound
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

def dispersionWeight (t : ℝ) := (1+t)^((7:ℝ)/6)

theorem dispersion_weight_pos {t : ℝ} (ht : 0≤t) : 0<dispersionWeight t := by
  unfold dispersionWeight; positivity

theorem dispersion_weight_mono {t T : ℝ} (ht : 0≤t) (le : t≤T) :
    dispersionWeight t≤dispersionWeight T :=
  Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

theorem dispersion_exp_bound {t : ℝ} (ht : 0≤t) :
    dispersionWeight t*Real.exp (-t)≤4 := by
  have e : dispersionWeight t≤(2*Real.exp (t/2))^2 := calc
    _ ≤ (1+t)^((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (t/2)]) 2
  apply (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans_eq
  rw [mul_pow,sq (Real.exp _),←Real.exp_add,add_halves,mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  norm_num

private theorem merge_peak {t P C D : ℝ} (ht : 0≤t) (pp : 0≤P) (cp : 0≤C) (dp : 0≤D)
    {x y : ℂ} (err : dispersionWeight t*‖x-y‖≤C) (img : ‖y‖≤D*(P+Real.exp (-t))) :
    dispersionWeight t*‖x‖≤(C+4*D)*(1+dispersionWeight t*P) := by
  have wp := (dispersion_weight_pos ht).le
  have e := mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) wp
  have g := mul_le_mul_of_nonneg_left img wp
  have p := mul_le_mul_of_nonneg_left (dispersion_exp_bound ht) dp
  linarith only [e,g,p,err,mul_nonneg (add_nonneg cp (mul_nonneg (by norm_num : (0:ℝ)≤3) dp))
    (mul_nonneg wp pp)]

/-- Unconditional reduction at the actual self-consistent mass. The velocity
box is fixed before specifying how small the mass neighborhood should be.
Small slabs are included by the energy bound. -/
theorem hartree_scalar_peak {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ R : ℝ,0<R ∧ ∀ η : ℝ,0<η →
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ),0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let m := physicalMassSq hν hε hs n M
      m∈Set.Icc (ν^2) (ν^2+η) ∧
      dispersionWeight t*positionMaximum U U⁻¹ t≤C*(1+dispersionWeight t*scalarPeak R m t) := by
  obtain ⟨R,Rp,far⟩ := scalar_outside_velocity (D:=2*ν^2) (sq_pos_of_pos hν)
  obtain ⟨E,C,ep,sm,cp,J,H,N,jp,err⟩ := weighted_hartree_images hν hb ha
  obtain ⟨F,r,L,fp,_,rp,lp,amp⟩ := physical_amplitude_strip hν
  let D := imageCost J H L r
  have dp : 0≤D := image_cost_nonneg J H lp rp
  let small := dispersionWeight (B*N)*(1/ν^2)
  have sp : 0≤small := mul_nonneg (dispersion_weight_pos (by positivity)).le (by positivity)
  refine ⟨R,Rp,?_⟩
  intro η hp
  let G := min E (min F (η*ν^2/3))
  have ge : G≤E := min_le_left ..
  refine ⟨G,C+4*D+small,by unfold G; positivity,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ge (by norm_num)) sm,by positivity,?_⟩
  intro n M inst aspect ε hε he hs t ht hw U m
  have b := he.trans (show G≤min F (η*ν^2/3) from min_le_right ..)
  refine ⟨physical_mass_close hν hε hs (b.trans (min_le_right ..)) n M,?_⟩
  have wp := (dispersion_weight_pos ht).le
  have pp := scalar_peak_nonneg R m t
  have pos := mul_nonneg wp pp
  by_cases hn : N≤n
  · have outside := far m (physical_mass_range hν hε hs n M) t ht
    have one (i j : Site n M) :
        dispersionWeight t*|positionReading U U⁻¹ t i j|≤
          (C+4*D)*(1+dispersionWeight t*scalarPeak R m t) := by
      have g := site_images_from_scalar hν hε hs rp lp (add_nonneg pp (Real.exp_pos (-t)).le)
        i j J H t (amp n M ε hε (b.trans (min_le_left ..)) hs) (both_signs_from_peak outside)
      have w := merge_peak ht pp cp.le dp (err n M hn aspect ε hε (he.trans ge) hs i j t ht hw) g
      rw [Complex.norm_real,Real.norm_eq_abs] at w
      exact w
    obtain ⟨ij,_,eq⟩ := Finset.exists_mem_eq_sup' (s:=univ) univ_nonempty
      (fun p : Site n M × Site n M => |positionReading U U⁻¹ t p.1 p.2|)
    unfold positionMaximum
    rw [eq]
    exact (one ij.1 ij.2).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right sp) (by linarith only [pos]))
  · have tn : t≤B*N := hw.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (lt_of_not_ge hn).le : (n:ℝ)≤N) hb)
    have g := physical_position_maximum_bound (n:=n) (M:=M) hν (by norm_num : (0:ℝ)≤1) hε hs ht
    have e : dispersionWeight t*positionMaximum U U⁻¹ t≤small :=
      (mul_le_mul_of_nonneg_left g wp).trans
        (mul_le_mul_of_nonneg_right (dispersion_weight_mono ht tn) (by positivity))
    exact e.trans ((le_add_of_nonneg_left (by positivity : 0≤C+4*D)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [pos])))

end
end SlabHeat3D
