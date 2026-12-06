import SlabHeat3D.Parts44Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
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

def integratedRate44 (W : Root) (D A : Mat) (j k y z : Fin 4) (L T ξ : ℝ) (l : S) :=
  ∫ t in Ioc L T,portPhase ξ t*rate44 W D A j k y z l t

def integratedDrift44 (W : Root) (D A : Mat) (j k y z : Fin 4) (L T ξ : ℝ) (l : S) :=
  ∫ t in Ioc L T,portPhase ξ t*primitive44 W (driftPair44 W D) A j k y z l t

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Δ" => Matrix.of (delta44 U ν ε)

/-- Remove exactly the integral with the derivative on the inner pair.
The two endpoints and the differentiated phase keep the physical ε². -/
theorem parts44_ends {A : Mat} {K L T : ℝ} (k : 0≤K) (h : PairBound A K)
    (l : 0≤L) (b : L≤T) (ξ : ℝ) (j r y z : Fin 4) :
    siteRMS44 (integratedRate44 U Δ A j r y z L T ξ-integratedDrift44 U Δ A j r y z L T ξ)≤
      ε^2*primitiveCost44 ν K*(2+|ξ| * T) := by
  let f := primitive44 U Δ A j r y z
  let w := fun i => ∫ t in Ioc L T,portPhase ξ t*f i t
  let v := fun t i => portPhase ξ t*f i t
  have u : integratedRate44 U Δ A j r y z L T ξ-integratedDrift44 U Δ A j r y z L T ξ=
      fun i => (v L i-v T i)+(ξ:ℂ)*Complex.I*w i := by
    funext i
    simp only [Pi.sub_apply,integratedRate44,rate44_integral p a s _ _ _ _ _ _ _ b,
      parts44,integratedDrift44,add_sub_cancel_right]
    rfl
  have g (t) (ht : 0≤t) : siteRMS44 (fun i => f i t)≤ε^2*primitiveCost44 ν K :=
    primitive44_rms p a s k h ht j r y z
  have q (t) (ht : 0≤t) : siteRMS44 (v t)≤ε^2*primitiveCost44 ν K := by
    unfold v
    rw [site44_mul,port_phase_unit,one_mul]
    exact g t ht
  have e : siteRMS44 w≤T*(ε^2*primitiveCost44 ν K) :=
    site44_interval (primitive44_cont p a s Δ A j r y z) l (l.trans b) ξ g
  rw [u]
  refine (site44_add (fun i => v L i-v T i) (fun i => (ξ:ℂ)*Complex.I*w i)).trans ?_
  rw [site44_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add ((site44_sub _ _).trans (add_le_add (q L l) (q T (l.trans b))))
    (mul_le_mul_of_nonneg_left e (abs_nonneg ξ))).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
