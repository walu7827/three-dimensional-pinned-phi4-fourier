import SlabHeat3D.QuantMirror
import SlabHeat3D.SlabContourTruncation
import SlabHeat3D.SiteContourIntegral
import SlabHeat3D.RightLineTruncation

/-!
# Quantitative contour truncation (time window explicit)

The `_q` forms of the three contour-truncation steps: all constants but `K,J` are chosen before
`B`, with `K≤e^{c_0(1+B)}`, `J≤c_0(1+B)` (from `ballistic_mirror_error_on_narrow_lines_q`).
-/

namespace SlabHeat3D
open Complex Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem physical_site_contour_truncation_on_narrow_lines_q {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E c0 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c0 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ K : ℝ,0<K ∧ K ≤ Real.exp (c0*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let err := fun k z => modeTruncationError hν hε hs n M k j.1 i.1 z J
    ‖faceModeAverage (i.2-j.2) (fun k => err k 0)‖≤K*Real.exp (-(n:ℝ)) ∧
    ∀ x : ℝ,|x|=η →
    (∫⁻ y : ℝ,ENNReal.ofReal ‖faceModeAverage (i.2-j.2) (fun k =>
      Complex.exp (verticalPoint x y*t)*err k (verticalPoint x y)/verticalPoint x y)‖)≤
      ENNReal.ofReal (K*Real.exp (-(n:ℝ))*Real.pi) := by
  obtain ⟨σ,sp,choose⟩ := ballistic_mirror_error_on_narrow_lines_q hν
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,c0,Ep,sm,hc0,N,chooseB⟩ := choose η ep inside
  refine ⟨E,c0,Ep,sm,hc0,N,fun B hb => ?_⟩
  obtain ⟨K,kp,hK,J,jp,hJ,bound⟩ := chooseB B hb
  refine ⟨K,kp,hK,J,jp,hJ,?_⟩
  intro n M inst hn ε hε he hs i j t ht htime err
  have pos (k : Face M) : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  constructor
  · apply face_mode_average_bound; intro k
    obtain ⟨p,r,d⟩ := contour_small_root_spec (pos k) (z:=0) (Or.inr rfl)
    exact (bound n M hn ε hε he hs k j.1 i.1 t ht htime).1 _ p r.le d
  · intro x hx
    apply vertical_absolute_error (by positivity); intro y
    apply face_mode_average_bound; intro k
    have xn : x≠0 := fun h => by rw [h,abs_zero] at hx; linarith only [hx,ep]
    obtain ⟨p,r,d⟩ := contour_small_root_spec (pos k) (z:=verticalPoint x y) (Or.inl xn)
    exact (bound n M hn ε hε he hs k j.1 i.1 t ht htime).2 x y hx _ p r.le d

theorem physical_site_absolute_contour_integral_on_narrow_lines_q {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E c0 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c0 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ K : ℝ,0<K ∧ K ≤ Real.exp (c0*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    ‖faceModeAverage (i.2-j.2) (fun k => modeTruncationError hν hε hs n M k j.1 i.1 0 J)‖≤K*Real.exp (-(n:ℝ)) ∧
    ∀ x : ℝ,|x|=η → let f := siteContourError hν hε hs i j J x t
      Integrable f ∧ (∫ y : ℝ,‖f y‖)≤K*Real.exp (-(n:ℝ))*Real.pi := by
  obtain ⟨σ,sp,choose⟩ := physical_site_contour_truncation_on_narrow_lines_q hν
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,c0,Ep,sm,hc0,N,chooseB⟩ := choose η ep inside
  refine ⟨E,c0,Ep,sm,hc0,N,fun B hb => ?_⟩
  obtain ⟨K,kp,hK,J,jp,hJ,bound⟩ := chooseB B hb
  refine ⟨K,kp,hK,J,jp,hJ,?_⟩
  intro n M inst hn ε hε he hs i j t ht htime
  obtain ⟨st,dy⟩ := bound n M hn ε hε he hs i j t ht htime
  refine ⟨st,?_⟩; intro x hx f
  have xn : x≠0 := fun h => by rw [h,abs_zero] at hx; linarith only [hx,ep]
  have m : Measurable f := measurable_site_contour_error hν hε hs i j J xn t
  have b : (∫⁻ y : ℝ,ENNReal.ofReal ‖f y‖)≤ENNReal.ofReal (K*Real.exp (-(n:ℝ))*Real.pi) := dy x hx
  have fi : Integrable f := ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr (b.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨fi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal fi.norm (Filter.Eventually.of_forall (fun y => norm_nonneg (f y)))] at b
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp b

theorem physical_right_line_truncation_on_narrow_lines_q {ν : ℝ} (hν : 0<ν) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E c0 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c0 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ K : ℝ,0<K ∧ K ≤ Real.exp (c0*(1+B)) ∧ ∃ J : ℕ,0<J ∧ (J:ℝ) ≤ c0*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let g := fun y => siteFiniteGreen hν hε hs i j (verticalPoint η y) J/verticalPoint η y
    Integrable (fun y => Complex.exp (verticalPoint η y*t)*g y) ∧
    ‖(cutoffPositionReading n M hν hg hε hs (n/5) t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤
      K*Real.exp (-(n:ℝ)) := by
  obtain ⟨σ,sp,choose⟩ := physical_site_absolute_contour_integral_on_narrow_lines_q hν
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,c0,Ep,sm,hc0,N,chooseB⟩ := choose η ep inside
  refine ⟨E,c0+1,Ep,sm,by positivity,N,fun B hb => ?_⟩
  obtain ⟨K,kp,hK,J,jp,hJ,bound⟩ := chooseB B hb
  have hK' : 3*K/2 ≤ Real.exp ((c0+1)*(1+B)) := by
    have h1 : (3:ℝ)/2 ≤ Real.exp (1+B) := by
      have := Real.add_one_le_exp (1+B); linarith
    calc 3*K/2 ≤ Real.exp (1+B)*Real.exp (c0*(1+B)) := by nlinarith
      _ = _ := by rw [← Real.exp_add]; ring_nf
  refine ⟨3*K/2,by positivity,hK',J,jp,hJ.trans (by nlinarith),?_⟩
  intro n M inst hn ε hε he hs i j t ht htime hg g
  let z := verticalPoint η
  let f := fun y => siteExactGreen hν hε hs i j (z y)/z y
  let w := fun y => Complex.exp (z y*t)
  let e := siteContourError hν hε hs i j J η t
  let D := K*Real.exp (-(n:ℝ))
  obtain ⟨st,b⟩ := bound n M hn ε hε he hs i j t ht htime
  rw [static_truncation_error_eq] at st
  obtain ⟨ei,en⟩ := b η (abs_of_pos ep)
  obtain ⟨fi,iv⟩ := physical_cutoff_line_inversion hν hε hs i j ep ht
  have wi : Integrable (fun y => w y*f y) := integrable_tilted_vertical fi η t
  have dif (y : ℝ) : w y*f y-w y*g y=e y := by
    rw [show e y=_ from site_contour_error_eq hν hε hs i j J η t y]; dsimp only [w,f,g,z]; ring
  have gi : Integrable (fun y => w y*g y) := by
    have h : (fun y => w y*g y)=fun y => w y*f y-e y := by funext y; linear_combination -(dif y)
    rw [h]; exact wi.sub ei
  refine ⟨gi,?_⟩
  let a := ((2*Real.pi:ℝ):ℂ)⁻¹
  have dj : lineIntegral η t f-lineIntegral η t g=a*(∫ y : ℝ,e y) := by
    change a*(∫ y,w y*f y)-a*(∫ y,w y*g y)=_
    rw [←mul_sub,←integral_sub wi gi,funext dif]
  have val : ‖a‖=(2*Real.pi)⁻¹ := by simp only [a,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi)]
  have hD : ‖lineIntegral η t f-lineIntegral η t g‖≤D/2 := by
    rw [dj,norm_mul,val]
    have hI : ‖∫ y : ℝ,e y‖≤D*Real.pi := (norm_integral_le_integral_norm _).trans en
    calc
      _ ≤ (2*Real.pi)⁻¹*(D*Real.pi) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by field_simp
  rw [iv]; unfold finiteRightReading
  change ‖(siteExactGreen hν hε hs i j 0-lineIntegral η t f)-(siteFiniteGreen hν hε hs i j 0 J-lineIntegral η t g)‖≤_
  rw [show ∀ a b c d : ℂ,(a-b)-(c-d)=(a-c)-(b-d) by intros; ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add st hD).trans_eq; dsimp only [D]; ring

end
end SlabHeat3D
