import SlabHeat3D.FaceAction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

private theorem restricted_pair {A : Set ℝ} (ma : MeasurableSet A) {B : ℝ}
    (ha : A ⊆ Set.Icc 0 B) {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (pf : ∀ t,0≤f t) (pg : ∀ t,0≤g t) {L : ℝ} (hL : 0≤L) {z : ℝ → ℂ}
    (h : ∀ t ∈ A,‖z t‖≤L*(f t*g t)) :
    ‖∫ t in A,z t‖≤L*(Real.sqrt (∫ t in A,f t^2)*Real.sqrt (∫ t in A,g t^2)) := by
  let μ := (volume : Measure ℝ).restrict A
  have a : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
    ((cf.pow 2).integrableOn_Icc.mono_set ha)
  have b : MemLp g 2 μ := (memLp_two_iff_integrable_sq cg.aestronglyMeasurable).mpr
    ((cg.pow 2).integrableOn_Icc.mono_set ha)
  have u : Integrable (fun t => L*(f t*g t)) μ := (a.integrable_mul b).const_mul L
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=g) (Eventually.of_forall pf) (Eventually.of_forall pg)
    (by simpa using a) (by simpa using b)
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) u
    ((ae_restrict_mem ma).mono h)).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hL
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using e

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

theorem restricted_face_energy (x : E → ℂ) (v : Bool) {S : Set ℝ} {B : ℝ}
    (hB : 0≤B) (ha : S ⊆ Set.Icc 0 B) :
    Real.sqrt (∫ t in S,cLength (faceSignal A x v t)^2)≤Real.sqrt (1/2)*cLength x := by
  have c := (face_length_cont A x v).pow 2
  have a : Continuous (fun t => cLength (fun o => slabEvolution A t x (faceIndex o))^2) :=
    (reading_length_cont fun o => slab_evolution_cont A continuous_id' continuous_const (faceIndex o)).pow 2
  have b := causal_port_bound hν he hs x hB
  simp only [sub_zero] at b
  apply le_trans _ b
  apply Real.sqrt_le_sqrt
  apply (setIntegral_mono_set c.integrableOn_Icc (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall ha)).trans
  exact integral_mono c.integrableOn_Icc a.integrableOn_Icc (fun t =>
    pow_le_pow_left₀ (coeff_nonneg _) (face_part_le (fun o => slabEvolution A t x (faceIndex o)) v) 2)

/-- R6 after (49). Test the full vector, using the output bound (44)
on the test and the actual restricted mass on the packet. -/
theorem face_action_bound (x : E → ℂ) (v : Bool) {S : Set ℝ} {B L : ℝ}
    (hB : 0≤B) (ms : MeasurableSet S) (ha : S ⊆ Set.Icc 0 B)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hL : 0≤L) (hp : ∀ t ∈ S,‖φ t‖≤L) :
    cLength (faceAction A x v φ S)≤
      L*Real.sqrt (1/2)*Real.sqrt (∫ t in S,cLength (faceSignal A x v t)^2) := by
  let y := faceAction A x v φ S
  have e : (∑ i,conj (y i)*faceAction A x v φ S i)=(cMass y:ℂ) := by
    change (∑ i,conj (y i)*y i)=_
    simp only [Complex.conj_mul',cMass,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [face_action_pair A x y v hφ ha] at e
  have u := restricted_pair ms ha (face_length_cont A y v) (face_length_cont A x v)
    (fun _ => coeff_nonneg _) (fun _ => coeff_nonneg _) hL
    (z:=fun t => φ t*∑ p,conj (faceSignal A y v t p)*faceSignal A x v t p)
    (fun t ht => by
      rw [norm_mul]
      exact mul_le_mul (hp t ht) (coeff_pair_le _ _) (norm_nonneg _) hL)
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (c_mass_nonneg _),←c_length_sq] at u
  have a := u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (restricted_face_energy hν he hs y v hB ha) (Real.sqrt_nonneg _)) hL)
  rcases (coeff_nonneg y).eq_or_lt with z|z
  · exact z.ge.trans (by positivity)
  apply le_of_mul_le_mul_left _ z
  rw [←sq]
  exact a.trans_eq (by ring)

end
end SlabHeat3D
