import SlabHeat3D.PathAngles
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
abbrev ThreeAngles := ℂ × ℂ × ℂ

def unitAngles : Set ThreeAngles :=
  Metric.sphere 0 1 ×ˢ Metric.sphere 0 1 ×ˢ Metric.sphere 0 1

def anglePoint (θ x y : ℝ) : ThreeAngles :=
  (Complex.exp (θ*I),Complex.exp (x*I),Complex.exp (y*I))

theorem angle_point_unit (θ x y : ℝ) : anglePoint θ x y ∈ unitAngles := by
  simp [unitAngles,anglePoint,Complex.norm_exp_ofReal_mul_I]

def shiftedPair (u h : ℂ) := u*Complex.exp (h*I)+conj u*Complex.exp (-(h*I))
def shiftedEnergy (m : ℝ) (u h : ThreeAngles) :=
  (m:ℂ)+6-shiftedPair u.1 h.1-shiftedPair u.2.1 h.2.1-shiftedPair u.2.2 h.2.2
def shiftedRoot (u h : ThreeAngles) := u.1*Complex.exp (h.1*I)
def signedBath (s : ℝ) (w : ℂ) := 1-(s:ℂ)*w^((1:ℂ)/2)*I

theorem shifted_pair_cos (θ : ℝ) (z : ℂ) :
    shiftedPair (Complex.exp (θ*I)) z=2*Complex.cos ((θ:ℂ)+z) := by
  unfold shiftedPair Complex.cos
  rw [←Complex.exp_conj,←Complex.exp_add,←Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring_nf

theorem shifted_energy_real {m : ℝ} (mp : 0<m) {u : ThreeAngles} (hu : u∈unitAngles) :
    ∃ w : ℝ,0<w ∧ shiftedEnergy m u 0=(w:ℂ) := by
  obtain ⟨a,b,c⟩ := hu
  simp only [Metric.mem_sphere,dist_zero_right] at a b c
  refine ⟨m+6-2*u.1.re-2*u.2.1.re-2*u.2.2.re,?_,?_⟩
  · linarith only [mp,(re_le_norm u.1).trans_eq a,(re_le_norm u.2.1).trans_eq b,(re_le_norm u.2.2).trans_eq c]
  · simp [shiftedEnergy,shiftedPair,Complex.add_conj]

theorem signed_bath_real (s : ℝ) {w : ℝ} (hw : 0<w) :
    signedBath s w=1-verticalPoint 0 (s*Real.sqrt w) := by
  rw [signedBath,vertical_point_parts,Real.sqrt_eq_rpow,Complex.ofReal_mul,Complex.ofReal_cpow hw.le]
  push_cast
  ring

theorem real_face_nonzero {s w : ℝ} (hs : ‖s‖=1) (hw : 0<w) {q : ℂ} (hq : ‖q‖=1) :
    1-signedBath s w*q≠0 := by
  have sn : s≠0 := norm_pos_iff.mp (by rw [hs]; norm_num)
  have yn := mul_ne_zero sn (Real.sqrt_pos.mpr hw).ne'
  intro h
  have e := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,hq,mul_one,signed_bath_real s hw] at e
  have b := Complex.sq_norm (1-verticalPoint 0 (s*Real.sqrt w))
  rw [←e,Complex.normSq_apply] at b
  simp [verticalPoint] at b
  exact yn (mul_eq_zero.mpr b)

theorem shifted_physical_energy {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
    (n M : ℕ) [NeZero M] (k : Face M) (θ : ℝ) :
    let m := ν^2+3*ε*periodicHartreeValue hν (by norm_num : (0:ℝ)≤1) hε n M hs
    shiftedEnergy m (anglePoint θ (transverseFrequency k.1) (transverseFrequency k.2)) 0=
      ((bandFrequency (slabBulkMass hν hε hs n M k) θ:ℂ))^2 := by
  intro m
  have dp : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε le_rfl hs k).1
  rw [←Complex.ofReal_pow,band_frequency_sq dp]
  simp only [shiftedEnergy,anglePoint,Prod.fst_zero,Prod.snd_zero,shifted_pair_cos,add_zero,slabBulkMass,normalBackground,m]
  push_cast
  ring

end
end SlabHeat3D
