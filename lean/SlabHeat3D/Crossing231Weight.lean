import SlabHeat3D.Crossing231Wave
import SlabHeat3D.Crossing231Energy
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology Matrix
open scoped ComplexConjugate SchwartzMap FourierTransform Matrix
variable {ν ℓ X : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (hg1 : (∫ x,‖g x‖^2)=1) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {b : ∀ n,Fin (n+1)} (hb : Tendsto (fun n : ℕ => ((Fin.val (b n)):ℝ)/n) atTop (𝓝 X))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (Fin.val (b n)) g)
local notation "Ω" => (fun n => bandFrequency (slabBulkMass hν (he n) (hs n) n (m n) (p n)) k)
local notation "Z" => (fun n => slabPacket (wrappedWindow g n) ((b n,p n,s),(k:WaveCircle)))
local notation "A" => (fun n => fourier ((Fin.val (b n)):ℤ) (k:WaveCircle))
local notation "D" => limitingNormalMass ν y z
local notation "R" => (fun n => fun i : Site n (m n) => Z n (Sum.inl i))
local notation "Q" => (fun n => qRow229 (U n)⁻¹ *ᵥ Z n)

local notation "W" => (fun n => flightLift (p n) (normalPacket (wrappedWindow g n) (b n) (k:WaveCircle)))
local notation "ω" => bandFrequency D k
local notation "cq" => (energyPolar s false/(ω:ℂ))

include hg1 hx hb in
theorem weight_wave231 :
    Tendsto (fun n => cLength (osc231 X (W n))) atTop (𝓝 0) := by
  have e := packet_position_limit g hg1 hx hb (fun _ => (k:WaveCircle))
    (a:=fun x => -(x:ℂ)) (by fun_prop)
  simp only [neg_sub_neg] at e
  have j := e.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at j
  apply squeeze_zero' (Eventually.of_forall fun _ => coeff_nonneg _) _ j
  filter_upwards [eventually_gt_atTop 0,wrapped_unit g hg1] with n hn hu
  have v := osc_normal231 hn X (p n) (normalPacket (wrappedWindow g n) (b n) (k:WaveCircle))
  rw [packet_normal_unit hu,mul_one] at v
  exact v

include scale hy hz hg hg1 hx hb in
theorem freeze231 :
    Tendsto (fun n => cLength (osc231 X (Q n))) atTop (𝓝 0) ∧
    Tendsto (fun n => cLength (osc231 X (pRow229 n (m n) *ᵥ Z n))) atTop (𝓝 0) := by
  have e := weight_wave231 p g k hg1 hx hb
  have r := wave_limit231 hν he hs scale p hy hz g hg s k hg1 hx hb
  have j := r.add (e.const_mul ‖cq‖)
  rw [mul_zero,add_zero] at j
  refine ⟨squeeze_zero (fun _ => coeff_nonneg _) (fun n => osc_approx231 hx _ _ _) j,?_⟩
  have v := e.const_mul ‖energyPolar s true‖
  rw [mul_zero] at v
  apply v.congr
  intro n
  rw [(wave_part231 p g s k (b:=b) n).2,←coeff_smul]
  congr 1
  funext i
  simp only [osc231,Pi.smul_apply,smul_eq_mul]
  ring

end
end SlabHeat3D
