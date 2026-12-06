import SlabHeat3D.FourRecordLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
private def chord (w : WaveCircle) := ‖fourier 1 w-1‖

private theorem chord_square (w : WaveCircle) : chord w^2=2-2*(fourier 1 w).re := by
  have a : ‖fourier 1 w‖=1 := Circle.norm_coe _
  have e := Complex.normSq_eq_norm_sq (fourier 1 w)
  rw [a,Complex.normSq_apply] at e
  rw [chord,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linarith

private theorem chord_add (x y : WaveCircle) : chord (x+y)≤chord x+chord y := by
  have a : fourier 1 (x+y)=fourier 1 x*fourier 1 y := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  have b : ‖fourier 1 y‖=1 := Circle.norm_coe _
  unfold chord
  rw [a,show fourier 1 x*fourier 1 y-1=(fourier 1 x-1)*fourier 1 y+(fourier 1 y-1) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,b,mul_one])

private def chords (ν : ℝ) (x : SlabWave) : Fin 4 → ℝ :=
  ![ν,chord x.1,chord x.2.1,chord x.2.2]

private theorem chord_energy {ν : ℝ} (p : 0<ν) (x : SlabWave) :
    (∑ i,chords ν x i^2)=bareFrequency ν (0,x)^2 := by
  simp [Fin.sum_univ_four,chords,chord_square,bare_frequency_square p,limitingNormalMass]
  ring

/-- R1 after the definition of q₃. Apply the Euclidean triangle
bound to the three chord lengths together with the positive mass. -/
theorem pinned_strict_triangle {ν : ℝ} (p : 0<ν) (x y : SlabWave) :
    bareFrequency ν (0,x+y)<bareFrequency ν (0,x)+bareFrequency ν (0,y) := by
  have a := Real.sum_mul_le_sqrt_mul_sqrt univ (chords ν x) (chords ν y)
  rw [chord_energy p,chord_energy p,Real.sqrt_sq (bare_frequency_pos p _).le,
    Real.sqrt_sq (bare_frequency_pos p _).le] at a
  have b : (∑ i,(chords ν x i+chords ν y i)^2)≤
      (bareFrequency ν (0,x)+bareFrequency ν (0,y))^2 := by
    have e (r t : ℝ) : (r+t)^2=r^2+t^2+2*(r*t) := by ring
    simp_rw [e,sum_add_distrib,←mul_sum,chord_energy p]
    linarith
  have c (v w : WaveCircle) : chord (v+w)^2≤(chord v+chord w)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (chord_add v w) _
  have d : bareFrequency ν (0,x+y)^2<(∑ i,(chords ν x i+chords ν y i)^2) := by
    rw [←chord_energy p]
    simp only [Fin.sum_univ_four,chords,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Prod.fst_add,Prod.snd_add]
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (by nlinarith) (c _ _)) (c _ _)) (c _ _)
  exact lt_of_pow_lt_pow_left₀ 2 (add_nonneg (bare_frequency_pos p _).le
    (bare_frequency_pos p _).le) (d.trans_le b)

end
end SlabHeat3D
