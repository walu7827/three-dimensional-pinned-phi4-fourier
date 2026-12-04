import SlabHeat3D.NativeTimeResolvent
namespace SlabHeat3D
open Complex MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem static_truncation_error_eq {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (i j : Site n M) (J : ℕ) :
    faceModeAverage (i.2-j.2) (fun k => modeTruncationError hν hε hs n M k j.1 i.1 0 J)=
    siteExactGreen hν hε hs i j 0-siteFiniteGreen hν hε hs i j 0 J := by
  simpa only [one_mul,modeTruncationError,siteExactGreen,siteFiniteGreen] using
    face_mode_average_linear (i.2-j.2) (fun k => (slabModePencil hν hε hs n M k 0)⁻¹ j.1 i.1)
      (fun k => finiteMirrorGreen hν hε hs n M k 0 (contourSmallRoot (slabBulkMass hν hε hs n M k) 0) j.1 i.1 J) 1

/-- Reconstruction keeps the same J terms in the static Green matrix and the
dynamic contour. Angular frequency uses dy/(2π). -/
def finiteRightReading {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (i j : Site n M) (J : ℕ) (x t : ℝ) :=
  siteFiniteGreen hν hε hs i j 0 J-lineIntegral x t (fun y =>
    siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y)

theorem physical_right_line_truncation_on_narrow_lines {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E K : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let g := fun y => siteFiniteGreen hν hε hs i j (verticalPoint η y) J/verticalPoint η y
    Integrable (fun y => Complex.exp (verticalPoint η y*t)*g y) ∧
    ‖(cutoffPositionReading n M hν hg hε hs (n/5) t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤
      K*Real.exp (-(n:ℝ)) := by
  obtain ⟨σ,sp,choose⟩ := physical_site_absolute_contour_integral_on_narrow_lines hν hb
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,K,Ep,sm,kp,J,N,jp,bound⟩ := choose η ep inside
  refine ⟨E,3*K/2,Ep,sm,by positivity,J,N,jp,?_⟩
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

theorem physical_right_line_truncation {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E K : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let g := fun y => siteFiniteGreen hν hε hs i j (verticalPoint η y) J/verticalPoint η y
    Integrable (fun y => Complex.exp (verticalPoint η y*t)*g y) ∧
    ‖(cutoffPositionReading n M hν hg hε hs (n/5) t i j:ℂ)-finiteRightReading hν hε hs i j J η t‖≤
      K*Real.exp (-(n:ℝ)) := by
  obtain ⟨σ,sp,choose⟩ := physical_right_line_truncation_on_narrow_lines hν hb
  obtain ⟨E,K,data⟩ := choose σ sp le_rfl
  exact ⟨σ,E,K,sp,data⟩

end
end SlabHeat3D
