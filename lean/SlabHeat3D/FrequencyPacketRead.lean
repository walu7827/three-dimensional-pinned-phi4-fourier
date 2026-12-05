import SlabHeat3D.FrequencyCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix (Site n M) (Site n M) ℝ
local notation "Quad" => J → J → ℂ
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "G" => gibbs n M ν 1 e

/-- The tested right side of (115), before multiplying by the density.
The sign is placed in the comparison of the two integrals. -/
def frequencyPacketRead (U : Root) (ν e B : ℝ) (u : Fin (n+1) → ℂ)
    (z : ℝ → H) (η : ℝ) :=
  sourceRead ν 1 e (B*n) (η/n)
    (fourthWick U (packetHessianL2 u (bareFrameClass (z η))))

theorem frequency_packet_measurable (B : ℝ) (u : Fin (n+1) → ℂ)
    {z : ℝ → H} (c : Continuous z) :
    Measurable (frequencyPacketRead W ν e B u z) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one he
  have k (i j : J) : Continuous (fun η => packetHessianL2 u (bareFrameClass (z η)) i j) := by
    have a := (packetMapL2 (M:=M) u).continuous.comp (bareFrameClass.continuous.comp c)
    exact (PiLp.continuous_apply (p:=2) _ (i,j)).comp a
  have h : Measurable (fun v : (ℝ × Ph) × ℝ =>
      (trueSource ν 1 e v.2 v.1.2:ℂ)*portPhase (v.1.1/n) v.2) := by
    refine (Complex.continuous_ofReal.measurable.comp
      ((transition_source_measurable p zero_le_one he).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mul ?_
    unfold portPhase
    fun_prop
  have a : Measurable (fun v : ℝ × Ph => oscillatorySource ν 1 e (B*n) (v.1/n) v.2) :=
    (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (B*n)))).measurable
  have b : Measurable (fun v : ℝ × Ph =>
      fourthWick W (packetHessianL2 u (bareFrameClass (z v.1))) (momentumReverse v.2)) := by
    unfold fourthWick energyAppellTensor halfSlots
    refine Finset.measurable_fun_sum _ fun v _ => Measurable.mul ?_
      (measurable_const.mul ((k _ _).measurable.comp measurable_fst))
    exact Complex.continuous_ofReal.measurable.comp
      ((energy_appell_growth W (referenceGibbs W) v).1.continuous.measurable.comp
        (by unfold momentumReverse; fun_prop))
  exact (((a.mul b).stronglyMeasurable.integral_prod_right' (ν:=G)).measurable).div_const _

theorem frequency_packet_bound (hn : 0<n) (hb : 0≤B) {u : Fin (n+1) → ℂ} (hu : cMass u=1)
    (z : ℝ → H) (η : ℝ) :
    ‖frequencyPacketRead W ν e B u z η‖≤shortSourceCost ν B*(Real.sqrt 2*‖z η‖) := by
  have a := short_read_hs (M:=M) p he s hn hb (η/n)
    (packetHessianL2 u (bareFrameClass (z η))) (packetHessianL2 u 0)
  have b := Real.sqrt_le_sqrt (packet_L2_difference (M:=M) hu (bareFrameClass (z η)) 0)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (norm_nonneg _),sub_zero,
    bareFrameClass.norm_map] at b
  have t : fourthWick W (packetHessianL2 u 0)=0 := by
    funext x
    simp [fourthWick,energyAppellTensor,halfSlots,packetHessianL2]
  rw [t,show sourceRead ν 1 e (B*n) (η/n) (0 : Ph → ℂ)=0 by simp [sourceRead],
    sub_zero] at a
  exact a.trans (mul_le_mul_of_nonneg_left b (short_source_cost_nonneg _ _))

end
end SlabHeat3D
