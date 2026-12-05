import SlabHeat3D.ImpactEnvelope
import SlabHeat3D.ImpactWindows
import SlabHeat3D.FaceSignal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Transfer the off-impact estimate to the exact trace. Only the
integrated error of the approximate wave is used at the impact times. -/
theorem away_mass_bound {x e : ℝ → ℝ} {B L : ℝ} {A : Set ℝ}
    (cx : Continuous x) (ce : Continuous e) (hb : 0≤B)
    (ma : MeasurableSet A) (ha : A ⊆ Set.Icc 0 B)
    (h : ∀ t ∈ A,x t^2≤2*e t^2+2*L^2) :
    (∫ t in A,x t^2)≤2*(∫ t in Set.Icc 0 B,e t^2)+2*(B*L^2) := by
  have c : Continuous (fun t => 2*e t^2+2*L^2) := by fun_prop
  have i := c.integrableOn_Icc (μ:=volume) (a:=0) (b:=B)
  apply (setIntegral_mono_on ((cx.pow 2).integrableOn_Icc.mono_set ha) (i.mono_set ha) ma h).trans
  apply (setIntegral_mono_set i (Eventually.of_forall fun t => by positivity)
    (Eventually.of_forall ha)).trans_eq
  have a : IntegrableOn (fun t => 2*e t^2) (Set.Icc 0 B) := (continuous_const.mul (ce.pow 2)).integrableOn_Icc
  have b : IntegrableOn (fun _ : ℝ => 2*L^2) (Set.Icc 0 B) := continuous_const.integrableOn_Icc
  rw [integral_add a b,integral_const_mul,setIntegral_const,
    Real.volume_real_Icc_of_le hb,sub_zero,smul_eq_mul]
  ring

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
include scale hy hz hg hk hx hb
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))

theorem physical_away_mass (hT : 0≤T) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J)
    {ρ : ℝ} (hp : 0<ρ) (v : Bool) (A : ℕ → Set ℝ)
    (ha : ∀ᶠ n in atTop,MeasurableSet (A n) ∧ A n ⊆ awayFromFace n T ρ τ (firstWall s k) J v) :
    Tendsto (fun n => ∫ t in A n,cLength (faceSignal (U n) (x n) v t)^2) atTop (𝓝 0) := by
  have dm := flight_mass_limit hν he hs (flight_coupling_limits he scale).1 hy hz
  have d : 0<D := (sq_pos_of_pos hν).trans_le
    (ge_of_tendsto' dm fun n => (physical_background_interval (n:=n) hν (he n) le_rfl (hs n) (p n)).1)
  obtain ⟨C,_,c⟩ := train_away_bound d dm hx hb s hk g J stop hp hT hg v
  let e := fun n t => cLength (fun o => flightError (U n) (P n) (p n) J t (faceIndex o))
  have u := (physical_propagation_limit hν he hs scale p hy hz g hg s hk hx hb hT J stop).2
  have err : Tendsto (fun n : ℕ => ∫ t in Set.Icc 0 (T*n),e n t^2) atTop (𝓝 0) := by
    have z := u.pow 2
    rw [show (0:ℝ)^2=0 by norm_num] at z
    simp only [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at z
    exact z
  have z := (err.const_mul 2).add ((integrated_away_scale T C).const_mul 2)
  rw [mul_zero,add_zero] at z
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ z
  filter_upwards [c,ha] with n cn an
  have ce : Continuous (e n) := by
    have a := port_error_cont (n:=n) hν (he n) (hs n) (p n) s k (b n) g hg J
    simpa only [Real.sqrt_sq (coeff_nonneg _)] using a.sqrt
  refine away_mass_bound (face_length_cont _ _ _) ce (by positivity) an.1
    (fun _ ht => (an.2 ht).1) (fun t ht => ?_)
  exact (face_signal_sq_le (U n) (P n) (p n) J v t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (cn t (an.2 ht)) 2) (by norm_num)))

end
end SlabHeat3D
