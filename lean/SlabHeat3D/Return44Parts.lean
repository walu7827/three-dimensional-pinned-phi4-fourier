import SlabHeat3D.Return44SameRate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ

local notation "Sq" => Matrix J J ℂ

/-- Terms after integration by parts in (126), with Δ kept inside
the diagonal throughout. The last integral contains the drift pair. -/
def parts44 (W : Root) (D : Sq) (A : Quad) (j k y z : Fin 4) (l : S) (L T ξ : ℝ) :=
  let f := primitive44 W D A j k y z l
  let g := primitive44 W (driftPair44 W D) A j k y z l
  portPhase ξ L*f L-portPhase ξ T*f T+
    (ξ:ℂ)*Complex.I*(∫ t in Ioc L T,portPhase ξ t*f t)+
    ∫ t in Ioc L T,portPhase ξ t*g t

theorem rate44_integral (D : Sq) (A : Quad) (j k y z : Fin 4) (l : S) {L T : ℝ}
    (h : L≤T) (ξ : ℝ) :
    (∫ t in Ioc L T,portPhase ξ t*rate44 U D A j k y z l t)=parts44 U D A j k y z l L T ξ := by
  let f := primitive44 U D A j k y z l
  let g := primitive44 U (driftPair44 U D) A j k y z l
  let r := rate44 U D A j k y z l
  let c := (ξ:ℂ)*Complex.I
  have a : Continuous (fun t => c*(portPhase ξ t*f t)) :=
    continuous_const.mul ((phase_cont ξ).mul (primitive44_cont hν he hs D A j k y z l))
  have b : Continuous (fun t => portPhase ξ t*g t) :=
    (phase_cont ξ).mul (primitive44_cont hν he hs _ A j k y z l)
  have e : Continuous (fun t => portPhase ξ t*r t) :=
    (phase_cont ξ).mul (rate44_cont U D A j k y z l)
  have d (t) : HasDerivAt (fun s => portPhase ξ s*f s)
      (c*(portPhase ξ t*f t)+portPhase ξ t*g t-portPhase ξ t*r t) t := by
    apply ((port_phase_deriv ξ t).fun_mul (primitive44_deriv hν he hs D A j k y z l t)).congr_deriv
    unfold f g c r
    ring
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (((a.add b).sub e).intervalIntegrable L T)
  rw [intervalIntegral.integral_of_le h] at q
  have ab : IntegrableOn (fun t => c*(portPhase ξ t*f t)+portPhase ξ t*g t) (Ioc L T) :=
    a.integrableOn_Ioc.add b.integrableOn_Ioc
  rw [integral_sub ab e.integrableOn_Ioc,
    integral_add a.integrableOn_Ioc b.integrableOn_Ioc,integral_const_mul] at q
  change (∫ t in Ioc L T,portPhase ξ t*r t)=portPhase ξ L*f L-portPhase ξ T*f T+
    c*(∫ t in Ioc L T,portPhase ξ t*f t)+(∫ t in Ioc L T,portPhase ξ t*g t)
  linear_combination -q

theorem same44_integral (D A : Quad) (r : Bool) (x y : J) (L T ξ : ℝ) :
    sameTrace44 D r (long44 U A L T ξ) x y=
      ∫ t in Ioc L T,portPhase ξ t*sameTrace44 D r (slots44 U A t 1) x y := by
  let f := fun a b t => D a b*(portPhase ξ t*slots44 U A t 1
    (if r then ![x,y,a,b] else ![a,b,x,y]))
  have i (a b) : IntegrableOn (f a b) (Ioc L T) :=
    (continuous_const.mul ((phase_cont ξ).mul (slots44_cont hν he hs A 1 _))).integrableOn_Ioc
  simp only [sameTrace44,long44,←integral_const_mul,mul_sum,mul_left_comm (portPhase ξ _) (D _ _)]
  exact ((integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))).trans
    (sum_congr rfl fun a _ => integral_finset_sum _ (fun b _ => i a b))).symm

/-- The other same-site pair in (125) uses the diagonal of Δ.
Both exchanged products retain the same free rows. -/
theorem position44_long (A : Quad) (x y : J) (L T ξ : ℝ) :
    let D := delta44 U ν ε
    let b := fun P Q : Rows => fun i => ∑ l,D (.inl l) (.inl l)*exchange44 P Q (cov44 U) i l
    sameTrace44 D false (long44 U A L T ξ) x y=
      ∫ t in Ioc L T,portPhase ξ t*(9*(
        (∑ i,b (native44 U A t 0) (native44 U A t 0) i*native44 U A t 0 i x*native44 U A t 3 i y)+
        ∑ i,b (native44 U A t 0) (native44 U A t 3) i*native44 U A t 0 i x*native44 U A t 0 i y)) := by
  dsimp only
  rw [same44_integral hν he hs]
  apply integral_congr_ae
  filter_upwards with t
  rw [same44_native hν he hs,same44_positions,same44_positions]

/-- Substitute the two exchanged families into the actual long
integral. No boundary or phase term has been discarded. -/
theorem r14_126_parts (A : Quad) (x y : J) {L T : ℝ} (h : L≤T) (ξ : ℝ) :
    let D := Matrix.of (delta44 U ν ε)
    sameTrace44 D true (long44 U A L T ξ) x y=
      9*((∑ l,pos44 l x*pos44 l y*parts44 U D A 0 0 0 3 l L T ξ)+
         (∑ l,pos44 l x*pos44 l y*parts44 U D A 0 3 0 0 l L T ξ)) := by
  intro D
  let w := fun l => pos44 l x*pos44 l y
  have i (j k y z l) : IntegrableOn
      (fun t => w l*(portPhase ξ t*rate44 U D A j k y z l t)) (Ioc L T) :=
    (continuous_const.mul ((phase_cont ξ).mul (rate44_cont U D A j k y z l))).integrableOn_Ioc
  have s (j k y z) := integrable_finset_sum univ (fun l _ => i j k y z l)
  have e (j k y z) :
      (∫ t in Ioc L T,∑ l,w l*(portPhase ξ t*rate44 U D A j k y z l t))=
      ∑ l,w l*parts44 U D A j k y z l L T ξ := by
    rw [integral_finset_sum _ (fun l _ => i j k y z l)]
    simp only [integral_const_mul,rate44_integral hν he hs D A _ _ _ _ _ h]
  rw [same44_integral hν he hs]
  simp only [rate44_native hν he hs,mul_left_comm (portPhase ξ _) (9:ℂ),mul_add (portPhase ξ _),
    mul_sum,mul_left_comm (portPhase ξ _) (pos44 _ x*pos44 _ y)]
  rw [integral_const_mul,integral_add (s 0 0 0 3) (s 0 3 0 0),e,e]

end
end SlabHeat3D.EulerSum
