import SlabHeat3D.MeanEstimate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "P" => native44 U

/-- Reattach the two remaining physical rows in (150) before integrating
in microscopic time. The entry order is retained for symmetrization. -/
def lift151 (W : Root) (A : Mat) (y z : Fin 4) (f : ℝ → S → ℂ)
    (L T ξ : ℝ) (b c : J) :=
  ∫ t in Icc L T,portPhase ξ t*
    ∑ i,f t i*(native44 W A t y i b*native44 W A t z i c)

theorem lift151_size {A : Mat} {d L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (ξ : ℝ) (y z : Fin 4) (f : ℝ → S → ℂ) (c : ∀ i,Continuous (fun t => f t i)) :
    size44 (lift151 U A y z f L T ξ)≤
      longRows44 ν d^2*(∫ t in Ioc L T,siteRMS44 (f t)) := by
  let r := fun t (x : J × J) => ∑ i,f t i*stack44 (P A t y) (P A t z) i x
  have u (x) : Continuous (fun t => r t x) :=
    continuous_finset_sum _ fun i _ => (c i).mul
      ((native44_cont U A y i x.1).mul (native44_cont U A z i x.2))
  have b : Continuous (fun t => longRows44 ν d^2*cLength (f t)) :=
    continuous_const.mul (reading_length_cont c)
  have q := length_integral_le (μ:=volume.restrict (Ioc L T))
    (f:=fun t x => portPhase ξ t*r t x)
    (fun x => ((phase_cont ξ).mul (u x)).integrableOn_Ioc) b.integrableOn_Ioc
  have e : ∀ᵐ t ∂volume.restrict (Ioc L T),
      cLength (fun x => portPhase ξ t*r t x)≤longRows44 ν d^2*cLength (f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨v,_⟩ := long44_rows p a s k h t (l.trans ht.1.le)
    have w := long_rows44_nonneg ν d
    rw [length_mul,port_phase_unit,one_mul,sq]
    exact return_frame_flip (mul_nonneg w w) (stack44_frame w w (v y) (v z)) (f t)
  have m := mul_le_mul_of_nonneg_left (q e) (inv_nonneg.mpr (Real.sqrt_nonneg Vol))
  rw [integral_const_mul,mul_left_comm] at m
  simp only [size44,rowHS,lift151,integral_Icc_eq_integral_Ioc,siteRMS44,integral_const_mul]
  exact m

def main151 (W L X : Root) (e : ℝ) (A : Mat) (v w y z : Fin 4) :=
  lift151 W A y z (fun t i => -deriv (primitive150 W L X e A v w i) t)

theorem deriv151_cont (A : Mat) (v w : Fin 4) (i : S) :
    Continuous (deriv (primitive150 U K Δ ε A v w i)) := by
  have e := funext (fun t => (r17_150 p a s A v w i t).deriv)
  rw [e]
  simp only [cPair,returnMomentum,rowJoin]
  have c := native44_cont U A
  fun_prop

end
end SlabHeat3D.EulerSum
