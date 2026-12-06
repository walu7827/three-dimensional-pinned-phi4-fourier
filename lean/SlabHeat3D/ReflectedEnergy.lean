import SlabHeat3D.SingleImage
import SlabHeat3D.PacketSquareRoot
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Energy coordinates of the entire constructed train (46). -/
def flightEnergy (U : Matrix (Site n M) (Site n M) ℝ) (P : FlightData n)
    (p : Face M) (J : ℕ) (t : ℝ) : SlabCoord (Site n M) → ℂ :=
  Sum.elim (complexStiffness U *ᵥ siteFlight P p J 0 t) (siteFlight P p J 1 t)

/-- R6 after (47). Keep the complex reflection product until the return
trip. The scalar phase, mirrored carrier and reversed envelope are in
reflectedProfile, and the normalized transverse wave is in polarLift. -/
def reflectedEnergy (P : FlightData n) (p : Face M) (j : ℕ) (t : ℝ) :=
  wallAmplitude P.d P.s P.wall P.k^j •
    polarLift p P.s (fun r : N => reflectedProfile P j t r.val)

theorem reflected_energy_parts {P : FlightData n} (hd : 0<P.d) (p : Face M) (j : ℕ) (t : ℝ) :
    reflectedEnergy P p j t=Sum.elim
      ((bandFrequency P.d P.k:ℂ) • flightLift p (fun r : N => frozenFlight P j 0 t r.val))
      (flightLift p (fun r : N => frozenFlight P j 1 t r.val)) := by
  have w := Complex.ofReal_ne_zero.mpr (band_frequency_pos hd P.k).ne'
  funext i
  cases i <;> simp only [reflectedEnergy,polarLift,Pi.smul_apply,smul_eq_mul,packetSite,
    packetMomentum,Sum.elim_inl,Sum.elim_inr,id_eq,energyPolar,flightLift,frozenFlight,
    carrierFactor,FlightData.wall,pow_zero,pow_one,flightRate,Complex.ofReal_mul,
    Bool.false_eq_true,if_false,if_true] <;>
    cases e : P.s <;> (try simp only [waveSign,Bool.false_eq_true,if_false,if_true,
      Complex.ofReal_neg,Complex.ofReal_one]) <;> field_simp

theorem reflected_initial (P : FlightData n) (p : Face M) :
    reflectedEnergy P p 0 0=polarLift p P.s (fun r =>
      openPacket P.g n P.b r*Complex.exp (((r.val:ℂ)-P.b)*P.k*I)) := by
  rw [reflectedEnergy,pow_zero,one_smul]
  congr 1
  funext r
  simp only [reflectedProfile,flightCarrier,flightCenter,imageCenter,imagePhase,flightChar,
    pow_zero,one_mul,mul_zero,add_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,
    openPacket,layerSample,Complex.ofReal_mul,Complex.ofReal_sub]
  ring_nf
  simp only [sub_eq_add_neg]
  ac_rfl

private theorem pair_length_le {ι : Type*} [Fintype ι] (q p : ι → ℂ) :
    cLength (Sum.elim q p)≤cLength q+cLength p := by
  apply le_of_sq_le_sq _ (add_nonneg (coeff_nonneg _) (coeff_nonneg _))
  rw [c_length_sq,add_sq,c_length_sq,c_length_sq]
  simp only [cMass,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  linarith [mul_nonneg (coeff_nonneg q) (coeff_nonneg p)]

theorem flight_energy_error {P : FlightData n} (hd : 0<P.d)
    (U : Matrix (Site n M) (Site n M) ℝ) (p : Face M) (J j : ℕ) (t : ℝ) :
    let w := bandFrequency P.d P.k
    let q := siteFlight P p J 0 t
    let f := fun l => flightLift p (fun r : N => frozenFlight P j l t r.val)
    cLength (flightEnergy U P p J t-reflectedEnergy P p j t)≤
      (cLength (complexStiffness U *ᵥ q-(w:ℂ) • q)+w*cLength (q-f 0))+
      cLength (siteFlight P p J 1 t-f 1) := by
  intro w q f
  rw [reflected_energy_parts hd]
  have a : flightEnergy U P p J t-Sum.elim ((w:ℂ) • f 0) (f 1)=
      Sum.elim (complexStiffness U *ᵥ q-(w:ℂ) • f 0) (siteFlight P p J 1 t-f 1) := by
    funext i
    cases i <;> rfl
  rw [a]
  apply (pair_length_le _ _).trans
  refine add_le_add ?_ le_rfl
  have e := coeff_add (complexStiffness U *ᵥ q-(w:ℂ) • q) ((w:ℂ) • (q-f 0))
  rw [coeff_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<w from band_frequency_pos hd _),
    smul_sub,sub_add_sub_cancel] at e
  exact e

end
end SlabHeat3D
