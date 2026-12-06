import SlabHeat3D.Polar206Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)

private def signWave (b : Bool) : WaveCircle ≃ᵐ WaveCircle :=
  if b then MeasurableEquiv.neg _ else MeasurableEquiv.refl _

private def signStep (b : Bool) : ℤ ≃ ℤ :=
  if b then Equiv.neg _ else Equiv.refl _

private theorem negChar (n : ℤ) (x : WaveCircle) :
    fourier n (-x)=conj (fourier n x) := by
  rw [fourier_apply,smul_neg]
  exact fourier_neg'

private theorem sign_char (b : Bool) (n : ℤ) (x : WaveCircle) :
    fourier n (signWave b x)=fourier (signStep b n) x := by
  cases b
  · rfl
  · exact (negChar n x).trans fourier_neg.symm

private theorem sign_cos (b : Bool) (x : WaveCircle) :
    (fourier 1 (signWave b x)).re=(fourier 1 x).re := by
  cases b
  · rfl
  · change (fourier 1 (-x)).re=_
    rw [negChar,Complex.conj_re]

private theorem sign_law (b : Bool) : MeasurePreserving (signWave b) waveHaar waveHaar := by
  cases b
  · exact MeasurePreserving.id _
  · unfold waveHaar
    exact Measure.measurePreserving_neg _

private theorem sign_of_cos {x y : WaveCircle} (h : (fourier 1 x).re=(fourier 1 y).re) :
    ∃ b,signWave b x=y := by
  have u (z : WaveCircle) : (fourier 1 z).re^2+(fourier 1 z).im^2=1 := by
    simpa [Complex.normSq_apply,sq,show ‖fourier 1 z‖=1 from Circle.norm_coe _] using
      Complex.normSq_eq_norm_sq (fourier 1 z)
  have e : (fourier 1 x).im^2=(fourier 1 y).im^2 := by
    have a := u x
    rw [h] at a
    linarith only [a,u y]
  have inj {a b : WaveCircle} (v : fourier 1 a=fourier 1 b) : a=b := by
    rw [fourier_one,fourier_one,Subtype.coe_inj] at v
    exact AddCircle.injective_toCircle (by positivity) v
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with t|t
  · exact ⟨false,inj (Complex.ext h t)⟩
  · refine ⟨true,inj ?_⟩
    change fourier 1 (-x)=_
    rw [negChar]
    exact Complex.ext h (by rw [Complex.conj_im,t,neg_neg])

include p in
/-- The three cosines determine the full time kernel, including its
Fourier coefficients cubed. Reflect exactly the required coordinates. -/
theorem h_cos211 {x y : SlabWave}
    (a : (fourier 1 x.1).re=(fourier 1 y.1).re)
    (b : (fourier 1 x.2.1).re=(fourier 1 y.2.1).re)
    (c : (fourier 1 x.2.2).re=(fourier 1 y.2.2).re) (t : ℝ) :
    h205 ν t x=h205 ν t y := by
  obtain ⟨i,r⟩ := sign_of_cos a
  obtain ⟨j,s⟩ := sign_of_cos b
  obtain ⟨l,u⟩ := sign_of_cos c
  let R := (signWave i).prodCongr ((signWave j).prodCongr (signWave l))
  let E := (signStep i).prodCongr ((signStep j).prodCongr (signStep l))
  have m : MeasurePreserving R waveLaw waveLaw := (sign_law i).prod ((sign_law j).prod (sign_law l))
  have q : R x=y := Prod.ext r (Prod.ext s u)
  have v (h : RelativeStep) (k : SlabWave) : stepWave h (R k)=stepWave (E h) k :=
    congrArg₂ (· * ·) (sign_char i _ _) (congrArg₂ (· * ·) (sign_char j _ _) (sign_char l _ _))
  have w (k : SlabWave) : link205 ν t (0,R k)=link205 ν t (0,k) := by
    rw [link_cos205 p,link_cos205 p]
    have z : bareFrequency ν (0,R k)=bareFrequency ν (0,k) := by
      change bareFrequency ν (0,signWave i k.1,signWave j k.2.1,signWave l k.2.2)=_
      simp only [bareFrequency,limitingNormalMass,sign_cos]
    rw [z]
  have d (h : RelativeStep) : localCoefficient (link205 ν t) 0 (E h)=
      localCoefficient (link205 ν t) 0 h := by
    unfold localCoefficient
    rw [←m.integral_comp R.measurableEmbedding (fun k => link205 ν t (0,k)*conj (stepWave h k))]
    simp only [w,v]
  unfold h205 haarCube205
  rw [←q,←E.tsum_eq (fun h => stepWave h x*localCoefficient (link205 ν t) 0 h^3)]
  exact tsum_congr fun h => by simp only [v,d]

end
end SlabHeat3D.EulerSum
