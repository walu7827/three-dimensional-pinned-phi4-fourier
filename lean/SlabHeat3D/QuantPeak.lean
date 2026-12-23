import SlabHeat3D.QuantImages
import SlabHeat3D.LocalScalarDispersion
import SlabHeat3D.SlabPositionDecay

/-!
# Quantitative slab position decay (le:decay with the time window explicit)

growing.tex, proof of le:gr-coarse: "The open-slab propagation up to time `(2B_*+2)n` costs
`e^{C(1+B_*)}`." **`slab_position_decay_q`**: there are `E,c` such that for every `B≥0`, on
`t≤Bn`, `positionMaximum≤e^{c(1+B)}(1+t)^{-7/6}`; the smallness `E` does not depend on `B`.
-/

namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

theorem merge_peak_q {t P C D : ℝ} (ht : 0≤t) (pp : 0≤P) (cp : 0≤C) (dp : 0≤D)
    {x y : ℂ} (err : dispersionWeight t*‖x-y‖≤C) (img : ‖y‖≤D*(P+Real.exp (-t))) :
    dispersionWeight t*‖x‖≤(C+4*D)*(1+dispersionWeight t*P) := by
  have wp := (dispersion_weight_pos ht).le
  have e := mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) wp
  have g := mul_le_mul_of_nonneg_left img wp
  have p := mul_le_mul_of_nonneg_left (dispersion_exp_bound ht) dp
  linarith only [e,g,p,err,mul_nonneg (add_nonneg cp (mul_nonneg (by norm_num : (0:ℝ)≤3) dp))
    (mul_nonneg wp pp)]

theorem peak_weighted_q {R m t K : ℝ} (rp : 0<R) (ht : 0≤t) (kp : 0<K)
    (h : 1≤t → ∀ k,boundedVelocity R t k → dispersionWeight t*‖scalarKernel m (-1) t k‖≤K) :
    dispersionWeight t*scalarPeak R m t≤K+dispersionWeight 1 := by
  have wp := dispersion_weight_pos ht
  by_cases long : 1≤t
  · apply le_add_of_le_of_nonneg _ (dispersion_weight_pos zero_le_one).le
    rw [mul_comm,←le_div_iff₀ wp]
    exact scalar_peak_le rp.le ht (fun k hk =>
      (le_div_iff₀ wp).mpr (by rw [mul_comm]; exact h long k hk))
  · have small := scalar_peak_le (m:=m) rp.le ht (fun k _ => scalar_kernel_unit_bound _ _ _ k)
    exact le_add_of_nonneg_of_le kp.le ((mul_le_of_le_one_right wp.le small).trans
      (dispersion_weight_mono ht (lt_of_not_ge long).le))

/-- The exponent of the scalar-peak constant. -/
def peakExp (c2 L r : ℝ) (N : ℕ) (ν : ℝ) : ℝ :=
  max (max c2 (Real.log (4*((2*c2+3)^2*(8*c2)*(((L*2)^2/(r/2)^2)/(2*r))*spectralMass r^3)+1)+3+
    c2*Real.log (max ((L/(r/2))^2) 1))+1) (Real.log ((1+N)^2*(1/ν^2)+1)+2+0*Real.log (max ((L/(r/2))^2) 1))+1

theorem peakExp_nonneg (c2 L r : ℝ) (N : ℕ) (ν : ℝ) (hc2 : 0 ≤ c2) : 0 ≤ peakExp c2 L r N ν := by
  unfold peakExp
  have := le_max_left c2 (Real.log (4*((2*c2+3)^2*(8*c2)*(((L*2)^2/(r/2)^2)/(2*r))*spectralMass r^3)+1)+3+
    c2*Real.log (max ((L/(r/2))^2) 1))
  have := le_max_left (max c2 (Real.log (4*((2*c2+3)^2*(8*c2)*(((L*2)^2/(r/2)^2)/(2*r))*spectralMass r^3)+1)+3+
    c2*Real.log (max ((L/(r/2))^2) 1))+1) (Real.log ((1+N)^2*(1/ν^2)+1)+2+0*Real.log (max ((L/(r/2))^2) 1))
  linarith

/-- **The scalar-peak constant is `e^{O(1+B)}`.** -/
theorem peak_const_bound {ν c2 B C L r : ℝ} {N J H : ℕ} (hν : 0<ν) (hc2 : 0 ≤ c2) (hb : 0 ≤ B) (rp : 0<r) (lp : 0<L)
    (hC : C ≤ Real.exp (c2*(1+B))) (hJ : (J:ℝ) ≤ c2*(1+B)) (hH : (H:ℝ) ≤ c2*(1+B)) :
    C+4*imageCost J H L r+dispersionWeight (B*N)*(1/ν^2) ≤ Real.exp (peakExp c2 L r N ν*(1+B)) := by
  set t := 1+B with htdef
  have ht : 1 ≤ t := by linarith
  set cw := ((L*2)^2/(r/2)^2)/(2*r)
  set Q := max ((L/(r/2))^2) 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have sm0 := (spectral_mass_pos r).le
  have hw0 : 0 ≤ waveMass J L r := wave_mass_nonneg J lp rp
  have hwm : waveMass J L r ≤ 8*c2*t*cw*Q^J := by
    refine (waveMass_le J lp rp).trans ?_
    have h8 : 8*(J:ℝ) ≤ 8*c2*t := by linarith
    have hq : 0 ≤ cw*Q^J := by positivity
    calc 8*(J:ℝ)*cw*Q^J = 8*(J:ℝ)*(cw*Q^J) := by ring
      _ ≤ 8*c2*t*(cw*Q^J) := mul_le_mul_of_nonneg_right h8 hq
      _ = _ := by ring
  have hcard : ((nearImages H).card:ℝ)^2 ≤ (2*c2+3)^2*t^2 := by
    rw [card_nearImages]
    have : 2*(H:ℝ)+3 ≤ (2*c2+3)*t := by nlinarith
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [mul_pow] at this; exact this
  have hD : 4*imageCost J H L r ≤ (4*((2*c2+3)^2*(8*c2)*cw*spectralMass r^3))*t^3*Q^J := by
    unfold imageCost
    have := mul_le_mul (mul_le_mul hcard hwm hw0 (by positivity)) (le_refl (spectralMass r^3))
      (by positivity) (by positivity)
    have e : (2*c2+3)^2*t^2*(8*c2*t*cw*Q^J)*spectralMass r^3=
        ((2*c2+3)^2*(8*c2)*cw*spectralMass r^3)*t^3*Q^J := by ring
    nlinarith
  have hs : dispersionWeight (B*N)*(1/ν^2) ≤ ((1+N)^2*(1/ν^2))*t^2*Q^0 := by
    unfold dispersionWeight
    have h1 : (1:ℝ) ≤ 1+B*N := by have : 0 ≤ B*N := by positivity
                                  linarith
    have h2 : (1+B*N)^((7:ℝ)/6) ≤ (1+B*N)^((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [Real.rpow_natCast] at h2
    have h3 : 1+B*N ≤ (1+N)*t := by rw [htdef]; have : (0:ℝ) ≤ N := Nat.cast_nonneg N
                                    nlinarith
    have h4 := pow_le_pow_left₀ (by linarith) h3 2
    rw [mul_pow] at h4
    have := mul_le_mul_of_nonneg_right (h2.trans h4) (by positivity : (0:ℝ) ≤ 1/ν^2)
    simp only [pow_zero, mul_one]; nlinarith
  have p1 := polyexp_bound (x:=4*((2*c2+3)^2*(8*c2)*cw*spectralMass r^3)) 3 J (by positivity) ht hQ hc2 hJ
  have p2 := polyexp_bound (x:=(1+N)^2*(1/ν^2)) (Q:=Q) (a:=0) 2 0 (by positivity) ht hQ le_rfl (by simp)
  have h12 := (add_le_add hC (hD.trans p1)).trans (exp_sum_bound ht)
  have hall := (add_le_add h12 (hs.trans p2)).trans (exp_sum_bound ht)
  refine hall.trans (le_of_eq ?_)
  simp only [peakExp,cw,Q]; push_cast
  congr 1

theorem hartree_scalar_peak_q {ν A : ℝ} (hν : 0<ν) (ha : 0≤A) :
    ∃ R : ℝ,0<R ∧ ∀ η : ℝ,0<η →
    ∃ E c3 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c3 ∧ ∀ B : ℝ,0 ≤ B → ∃ C : ℝ,0<C ∧ C ≤ Real.exp (c3*(1+B)) ∧
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ),0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      let m := physicalMassSq hν hε hs n M
      m∈Set.Icc (ν^2) (ν^2+η) ∧
      dispersionWeight t*positionMaximum U U⁻¹ t≤C*(1+dispersionWeight t*scalarPeak R m t) := by
  obtain ⟨R,Rp,far⟩ := scalar_outside_velocity (D:=2*ν^2) (sq_pos_of_pos hν)
  obtain ⟨E,c2,ep,sm,hc2,N,chooseB⟩ := weighted_hartree_images_q hν ha
  obtain ⟨F,r,L,fp,_,rp,lp,amp⟩ := physical_amplitude_strip hν
  refine ⟨R,Rp,?_⟩
  intro η hp
  let G := min E (min F (η*ν^2/3))
  have ge : G≤E := min_le_left ..
  refine ⟨G,peakExp c2 L r N ν,by unfold G; positivity,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ge (by norm_num)) sm,peakExp_nonneg c2 L r N ν hc2,fun B hb => ?_⟩
  obtain ⟨C,cp,hC,J,H,jp,hJ,hH,err⟩ := chooseB B hb
  let D := imageCost J H L r
  have dp : 0≤D := image_cost_nonneg J H lp rp
  let small := dispersionWeight (B*N)*(1/ν^2)
  have sp : 0≤small := mul_nonneg (dispersion_weight_pos (by positivity)).le (by positivity)
  refine ⟨C+4*D+small,by positivity,peak_const_bound hν hc2 hb rp lp hC hJ hH,?_⟩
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
      have w := merge_peak_q ht pp cp.le dp (err n M hn aspect ε hε (he.trans ge) hs i j t ht hw) g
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

theorem position_decay_of_local_scalar_q {ν A : ℝ} (hν : 0<ν) (ha : 0≤A)
    (disp : LocalScalarDispersion ν) :
    ∃ E c : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c ∧ ∀ B : ℝ,0 ≤ B →
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ),0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      positionMaximum U U⁻¹ t≤Real.exp (c*(1+B))*(1+t)^(-((7:ℝ)/6)) := by
  obtain ⟨R,rp,h⟩ := hartree_scalar_peak_q hν ha
  obtain ⟨η,K,ep,kp,d⟩ := disp R rp
  obtain ⟨E,c3,pos,sm,hc3,chooseB⟩ := h η ep
  have w := dispersion_weight_pos zero_le_one
  set x := 1+(K+dispersionWeight 1)
  have hx : 0<x := by positivity
  refine ⟨E,c3+(abs (Real.log x)+1),pos,sm,by positivity,fun B hb => ?_⟩
  obtain ⟨C,cp,hC,b⟩ := chooseB B hb
  intro n M inst aspect ε hε he hs t ht hw U
  have hCx : C*x ≤ Real.exp ((c3+(abs (Real.log x)+1))*(1+B)) := by
    have h1 := lin_exp_bound hx hb
    have h2 : x ≤ Real.exp ((abs (Real.log x)+1)*(1+B)) := by nlinarith
    calc C*x ≤ Real.exp (c3*(1+B))*Real.exp ((abs (Real.log x)+1)*(1+B)) :=
          mul_le_mul hC h2 hx.le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hCx (Real.rpow_nonneg (by linarith) _))
  obtain ⟨hm,g⟩ := b n M aspect ε hε he hs t ht hw
  have e := peak_weighted_q rp ht kp (d _ hm t)
  have u := g.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) cp.le)
  rw [Real.rpow_neg (by positivity : 0≤1+t),←div_eq_mul_inv]
  apply (le_div_iff₀ (dispersion_weight_pos ht)).mpr
  rw [mul_comm]
  exact u

/-- **le:decay, quantitative in the time window.** -/
theorem slab_position_decay_q {ν A : ℝ} (hν : 0<ν) (ha : 0≤A) :
    ∃ E c : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0 ≤ c ∧ ∀ B : ℝ,0 ≤ B →
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ), 0≤t → t≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      positionMaximum U U⁻¹ t≤Real.exp (c*(1+B))*(1+t)^(-((7:ℝ)/6)) :=
  position_decay_of_local_scalar_q hν ha (Dispersion.local_scalar_dispersion hν)

end
end SlabHeat3D
