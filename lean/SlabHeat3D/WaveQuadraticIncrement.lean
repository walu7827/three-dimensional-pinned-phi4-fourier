import SlabHeat3D.CollisionParameterSpace
import SlabHeat3D.PlaneDifference
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open Dispersion

private def velocityAt (m : ℝ) (z : RealTriple) := (wave m z)⁻¹ • sine z

private theorem tangent (m : ℝ) (z : RealTriple) : Stationary m (velocityAt m z) z := by
  intro u
  simp only [first,Dispersion.slope,velocityAt,dot3,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- R4 rationalization at a moving base point. The tangent is subtracted
separately on each leg and will cancel only in the signed sum. -/
def waveTangentDen (m : ℝ) (z h : RealTriple) := planeDen m (velocityAt m z) z h

def waveQuadratic (m : ℝ) (z h u v : RealTriple) :=
  planeNum (velocityAt m z) z h u v / waveTangentDen m z h

theorem wave_tangent_den_pos {m : ℝ} (p : 0<m) (z : RealTriple) :
    0<waveTangentDen m z 0 := by
  simpa [waveTangentDen,planeDen,dot3] using add_pos (wave_pos p z) (wave_pos p z)

theorem wave_quadratic_center {m : ℝ} (p : 0<m) (z u v : RealTriple) :
    waveQuadratic m z 0 u v=fderiv ℝ (fderiv ℝ (wave m)) z u v/2 := by
  rw [wave_second p]
  exact plane_center (tangent m z) u v

theorem wave_quadratic_symm (m : ℝ) (z h u v : RealTriple) :
    waveQuadratic m z h u v=waveQuadratic m z h v u := by
  unfold waveQuadratic planeNum
  ring

theorem wave_quadratic_exact {m : ℝ} (p : 0<m) (z h : RealTriple)
    (n : waveTangentDen m z h≠0) :
    wave m (z+h)-wave m z-fderiv ℝ (wave m) z h=waveQuadratic m z h h h := by
  have a (x v : ℝ) : HasDerivAt (fun r : ℝ => x+r*v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
  have b : Along (fun r : ℝ => z+r • h) h 0 := ⟨a _ _,a _ _,a _ _⟩
  have d : HasDerivAt (fun r : ℝ => z+r • h) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add z
  have e : fderiv ℝ (wave m) z h=dot3 (velocityAt m z) h := by
    have t := ((angular_wave_analytic p).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 d
    refine Eq.trans ?_ (sub_eq_zero.mp (tangent m z h))
    simpa only [zero_smul,add_zero] using t.unique (wave_along p b)
  rw [e,waveQuadratic,eq_div_iff n]
  have q := plane_difference p (tangent m z h)
  unfold waveTangentDen
  simp only [phase,dot3,Prod.fst_add,Prod.snd_add] at q ⊢
  linear_combination q

theorem wave_quadratic_sum (m : ℝ) (z h : RealTriple) (v : Fin 3 → RealTriple)
    (y : Fin 3 → ℝ) :
    waveQuadratic m z h (∑ i,y i • v i) (∑ i,y i • v i)=
      ∑ i,∑ j,y i*y j*waveQuadratic m z h (v i) (v j) := by
  have a (w : RealTriple) :
      waveQuadratic m z h (∑ i,y i • v i) w=∑ i,y i*waveQuadratic m z h (v i) w := by
    simp only [Fin.sum_univ_three,waveQuadratic,planeNum,dot3,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [a]
  apply sum_congr rfl
  intro i _
  rw [wave_quadratic_symm,a,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [wave_quadratic_symm,mul_assoc]

theorem wave_quadratic_smooth {m : ℝ} (p : 0<m) {z h : MorsePoint → RealTriple}
    (a : ContDiffAt ℝ ⊤ z 0) (b : ContDiffAt ℝ ⊤ h 0) (e : h 0=0) :
    ContDiffAt ℝ ⊤ (fun x => waveTangentDen m (z x) (h x)) 0 ∧
    ∀ u v,ContDiffAt ℝ ⊤ (fun x => waveQuadratic m (z x) (h x) u v) 0 := by
  have c := angular_wave_analytic p
  have s : ContDiffAt ℝ ⊤ (fun x => velocityAt m (z x)) 0 := by
    unfold velocityAt sine
    exact ((c.contDiffAt.comp 0 a).inv (wave_pos p _).ne').smul
      (a.fst.sin.prodMk (a.snd.fst.sin.prodMk a.snd.snd.sin))
  have d : ContDiffAt ℝ ⊤ (fun x => waveTangentDen m (z x) (h x)) 0 := by
    unfold waveTangentDen planeDen dot3
    exact ((c.contDiffAt.comp 0 (a.add b)).add (c.contDiffAt.comp 0 a)).add
      (((s.fst.mul b.fst).add (s.snd.fst.mul b.snd.fst)).add (s.snd.snd.mul b.snd.snd))
  refine ⟨d,fun u v => ContDiffAt.div ?_ d (by rw [e]; exact (wave_tangent_den_pos p _).ne')⟩
  have w {f g : MorsePoint → ℝ} (i : ContDiffAt ℝ ⊤ f 0) (j : ContDiffAt ℝ ⊤ g 0)
      (t : g 0=0) : ContDiffAt ℝ ⊤ (fun x => cosineWeight (f x) (g x)) 0 := by
    have r := smooth_rem2 Real.analyticAt_cos ⊤
    have l := smooth_rem2 Real.analyticAt_sin ⊤
    rw [←t] at r l
    exact ((contDiffAt_const.mul i.cos).mul (r.comp 0 j)).add
      ((contDiffAt_const.mul i.sin).mul (l.comp 0 j))
  have q (l : RealTriple) : ContDiffAt ℝ ⊤ (fun x => dot3 (velocityAt m (z x)) l) 0 :=
    ((s.fst.mul contDiffAt_const).add (s.snd.fst.mul contDiffAt_const)).add
      (s.snd.snd.mul contDiffAt_const)
  have i := w a.fst b.fst (by simp [e])
  have j := w a.snd.fst b.snd.fst (by simp [e])
  have l := w a.snd.snd b.snd.snd (by simp [e])
  exact ((((i.mul contDiffAt_const).mul contDiffAt_const).add
    ((j.mul contDiffAt_const).mul contDiffAt_const)).add
    ((l.mul contDiffAt_const).mul contDiffAt_const)).sub ((q u).mul (q v))

end
end SlabHeat3D
