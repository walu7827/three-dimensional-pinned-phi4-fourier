import SlabHeat3D.PhysicalRoundTrip
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Time a/n of impact i+1 in R6. Its kinetic time in (45) is ℓ times
this value. Image i is incoming, image i+1 is outgoing. -/
def impactTime (d X : ℝ) (s : Bool) (k : ℝ) (i : ℕ) :=
  (firstSpan (firstWall s k) X+i)/normalTravel d k

def impactInterval (n : ℕ) (τ ρ : ℝ) : Set ℝ :=
  Set.Icc ((τ-ρ)*n) ((τ+ρ)*n)

def outsideImpacts (n : ℕ) (T ρ : ℝ) (τ : ℕ → ℝ) (J : ℕ) :=
  Set.Icc 0 (T*n) \ ⋃ i < J,impactInterval n (τ i) ρ

/-- Times separated from all hits of one specified face, including the
gaps between windows and each window belonging to the opposite face. -/
def awayFromFace (n : ℕ) (T ρ : ℝ) (τ : ℕ → ℝ) (w : Bool) (J : ℕ) (v : Bool) :=
  {t ∈ Set.Icc 0 (T*n) | ∀ i < J,imageWall w i=v → ρ≤|t/n-τ i|}

theorem normal_travel_pos {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0) :
    0<normalTravel d k :=
  div_pos (abs_pos.mpr hk) (band_frequency_pos hd _)

theorem normal_travel_limit {d : ℕ → ℝ} {D : ℝ} (hD : 0<D)
    (hd : Tendsto d atTop (𝓝 D)) (k : ℝ) :
    Tendsto (fun n => normalTravel (d n) k) atTop (𝓝 (normalTravel D k)) := by
  have c : Continuous (fun z => bandFrequency z k) := by unfold bandFrequency; fun_prop
  exact tendsto_const_nhds.div ((c.tendsto D).comp hd) (band_frequency_pos hD _).ne'

theorem impact_time_limit {d b : ℕ → ℝ} {D X k : ℝ} (hD : 0<D)
    (hd : Tendsto d atTop (𝓝 D)) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (s : Bool) (hk : Real.sin k≠0) (i : ℕ) :
    Tendsto (fun n => impactTime (d n) (b n/n) s k i) atTop (𝓝 (impactTime D X s k i)) := by
  have c : Continuous (firstSpan (firstWall s k)) := by
    cases firstWall s k <;> unfold firstSpan <;>
      simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  exact (((c.tendsto X).comp hb).add_const (i:ℝ)).div (normal_travel_limit hD hd k)
    (normal_travel_pos hD hk).ne'

theorem front_impact_distance (P : FlightData n) (hn : 0<n) (hd : 0<P.d)
    (hk : Real.sin P.k≠0) (i : ℕ) (t : ℝ) :
    |wallRow n (imageWall P.wall i)-flightCenter P i t|=
      (normalTravel P.d P.k*|t/n-impactTime P.d (P.b/n) P.s P.k i|)*n := by
  have p : (0:ℝ)<n := by positivity
  have v := normal_travel_pos hd hk
  have e : |wallRow n (imageWall P.wall i)-flightCenter P i t|/n=
      |firstSpan (imageWall P.wall i) (flightCenter P i t/n)| := by
    cases imageWall P.wall i <;> simp only [wallRow,firstSpan,if_true,Bool.false_eq_true,if_false,
      zero_sub,abs_neg]
    · rw [abs_div,abs_of_pos p]
    · rw [←show |((n:ℝ)-flightCenter P i t)/n|=|(n:ℝ)-flightCenter P i t|/n by
        rw [abs_div,abs_of_pos p],sub_div,div_self p.ne']
  apply (div_eq_iff p.ne').mp
  rw [e,scaled_image_gap P hn,rayGap,impactTime,abs_sub_comm (t/n),
    ←show |normalTravel P.d P.k* ((firstSpan (firstWall P.s P.k) (P.b/n)+i)/
      normalTravel P.d P.k-t/n)|=normalTravel P.d P.k*
      |(firstSpan (firstWall P.s P.k) (P.b/n)+i)/normalTravel P.d P.k-t/n| by
        rw [abs_mul,abs_of_pos v],mul_sub,mul_div_cancel₀ _ v.ne']

theorem back_impact_distance (P : FlightData n) (i : ℕ) (t : ℝ) :
    |wallRow n (!(imageWall P.wall (i+1)))-flightCenter P (i+1) t|=
      |wallRow n (imageWall P.wall i)-flightCenter P i t| := by
  rw [imageWall,Bool.not_not,flightCenter,imageCenter,pow_succ,flightCenter]
  apply abs_eq_abs.mpr
  right
  ring

end
end SlabHeat3D
