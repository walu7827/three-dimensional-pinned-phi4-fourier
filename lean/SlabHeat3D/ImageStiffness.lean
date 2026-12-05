import SlabHeat3D.SingleImage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Missing normal bond at a free end. Friction does not enter the
stiffness action used to pass to energy coordinates. -/
def endBond (P : FlightData n) (J : ℕ) (t : ℝ) (v : Bool) :=
  flightTrain P J 0 t (wallRow n v+waveSign v)-flightTrain P J 0 t (wallRow n v)

def rowStiffnessError (P : FlightData n) (V : ℕ → ℂ) (J : ℕ) (t : ℝ) (r : N) :=
  V r.val*flightTrain P J 0 t r.val+
    (if r=0 then endBond P J t false else 0)+
    (if r=Fin.last n then endBond P J t true else 0)-
    (flightTrain P J 2 t r.val+(bandFrequency P.d P.k:ℂ)^2*flightTrain P J 0 t r.val)

/-- Apply the two neighbouring bond shifts by the exact (46) stencil.
The two missing bonds and the full layer contrast remain explicit. -/
theorem image_stiffness_action {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
    (p : Face M) (s : Bool) (k b : ℝ) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u)) (J : ℕ) (t : ℝ) :
    let P := slabFlight (n:=n) hν he hs p s k b g
    let K := physicalHartree n M hν (by norm_num : (0:ℝ)≤1) he hs
    let V := openLayerContrast hν he hs n M
    complexStiffness K *ᵥ siteFlight P p J 0 t-(bandFrequency P.d k:ℂ)^2 • siteFlight P p J 0 t=
      flightLift p (rowStiffnessError P V J t) := by
  intro P K V
  have d := slab_flight_pos (n:=n) hν he hs p s k b g
  funext i
  have e := flight_layer_equation ν ε
    (periodicHartreeValue hν (by norm_num : (0:ℝ)≤1) he n M hs)
    (fun l => hartreeProfile n M hν (by norm_num : (0:ℝ)≤1) he hs (l,0)) p
    (flightTrain P J 0 t) (fun _ => 0) (flightTrain P J 2 t)
    (flight_train_stencil d hg J t) i.1
  simp only [mul_zero,add_zero,ghostError] at e
  unfold K V siteFlight
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,physical_flight_lift]
  simp only [flightLift,rowStiffnessError,endBond,openLayerContrast,layerContrast,
    dif_pos (Nat.le_of_lt_succ i.1.isLt)]
  change _-(_*_) = (_-(_+(bandFrequency P.d k:ℂ)^2*_))*_
  linear_combination transverseWave p i.2 * e

theorem frozen_acceleration (P : FlightData n) (j : ℕ) (t r : ℝ) :
    frozenFlight P j 2 t r+(bandFrequency P.d P.k:ℂ)^2*frozenFlight P j 0 t r=0 := by
  have e : flightRate P.d P.s P.k^2= -(bandFrequency P.d P.k:ℂ)^2 := by
    rw [flightRate,mul_pow,neg_sq,←Complex.ofReal_pow,mul_pow,wave_sign_sq,
      Complex.I_sq,one_mul,Complex.ofReal_pow]
    ring
  simp only [frozenFlight,carrierFactor,e,pow_zero]
  ring

variable {d b t : ℕ → ℝ} {s : Bool} {k D X T : ℝ} {j : ℕ}
    (h : InteriorRay d b t s k j D X T) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (fun n => (FlightData.mk (n:=n) (d n) s k (b n) g))
include h hg

theorem InteriorRay.end_bond_bound (J : ℕ) (v : Bool) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,‖endBond (P n) J (t n) v‖≤C*packetRowScale n := by
  obtain ⟨A,hA,a⟩ := h.wall_rows g hg J 0 v (waveSign v) (by cases v <;> simp [waveSign])
  obtain ⟨B,hB,u⟩ := h.wall_rows g hg J 0 v 0 (by simp)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [a,u] with n hn en
  rw [add_zero] at en
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hn en)

theorem InteriorRay.acceleration_bound {J : ℕ} (hj : j≤J) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ r ∈ Set.Icc (0:ℝ) n,
      ‖flightTrain (P n) J 2 (t n) r+(bandFrequency (d n) k:ℂ)^2*
        flightTrain (P n) J 0 (t n) r‖≤C*packetRowScale n := by
  obtain ⟨A,hA,a⟩ := h.train_error g hg hj 2
  obtain ⟨B,hB,u⟩ := h.train_error g hg hj 0
  obtain ⟨_,_,e⟩ := h.bounds
  have p := h.pos
  refine ⟨A+(D+5)*B,by positivity,?_⟩
  filter_upwards [a,u,e] with n an un en
  intro r hr
  have f := band_frequency_pos ((half_pos p).trans_le en.2.1.1) k
  have z : ‖(bandFrequency (d n) k:ℂ)^2‖≤D+5 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos f,
      band_frequency_sq ((half_pos p).trans_le en.2.1.1)]
    linarith [en.2.1.2,Real.neg_one_le_cos k]
  have eq := frozen_acceleration (P n) j (t n) r
  change frozenFlight _ _ _ _ _+(bandFrequency (d n) k:ℂ)^2*_=0 at eq
  rw [←sub_zero (flightTrain _ _ 2 _ _+_),←eq,add_sub_add_comm,←mul_sub,add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (an r hr)
    ((norm_mul _ _).le.trans (mul_le_mul z (un r hr) (norm_nonneg _) (by positivity))))

end
end SlabHeat3D
