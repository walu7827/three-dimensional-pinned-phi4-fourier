import SlabHeat3D.Crossing231Weight
import SlabHeat3D.Crossing231Weighted
import SlabHeat3D.Crossing232Tests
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

include scale hy hz hg hg1 hx hb in
theorem storage_symbol231 :
    Tendsto (fun n => cPair (storageMat229 (U n)) (Z n) (fun i => conj (Z n i))) atTop
      (𝓝 ((1/2-X:ℝ):ℂ)) := by
  obtain ⟨d,f⟩ := freeze231 hν he hs scale p hy hz g hg s k hg1 hx hb
  have e := (f.add (d.mul_const (forwardCost ν 1))).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2*(1+1/ν)^2))
  simp only [zero_mul,mul_zero,add_zero,←mul_div_assoc,mul_one] at e
  have t : Tendsto (fun n => storeForm229 (U n) (Z n) (fun i => conj (Z n i))) atTop
      (𝓝 ((1/2-X:ℝ):ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
    filter_upwards [wave_norm231 p g s k hg1 (b:=b)] with n h
    exact weighted_error231 hν (he n) (hs n) X (Z n) h.2
  simpa only [store_diag231,Complex.ofReal_re] using (Complex.continuous_re.continuousAt.tendsto.comp t).ofReal

end
end SlabHeat3D
