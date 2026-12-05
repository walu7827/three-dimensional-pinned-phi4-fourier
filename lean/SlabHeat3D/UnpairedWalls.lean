import SlabHeat3D.DistantGhost
import SlabHeat3D.WallSeparation
import SlabHeat3D.PhysicalLayerLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

theorem unpaired_wall_bound {d b : ℕ → ℝ} {D X T : ℝ} (hD : 0<D)
    (hd : Tendsto d atTop (𝓝 D)) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/n) atTop (𝓝 X)) (hT : 0≤T)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,
      let P : FlightData n := ⟨d n,s,k,b n,g⟩
      ∀ t ∈ Set.Icc 0 (T*n),∀ v,‖unpairedGhost P J t v‖≤C/(n*Real.sqrt (packetWidth n)) := by
  obtain ⟨δ,hδ,e⟩ := unpaired_separation hD hd hx hb s k g J stop
  obtain ⟨A,hA,a⟩ := distant_ghost_bound (D:=D+1) (half_pos hD) hT hδ g hg s k 0
  obtain ⟨B,hB,c⟩ := distant_ghost_bound (D:=D+1) (half_pos hD) hT hδ g hg s k J
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [e,a,c,hd.eventually (Icc_mem_nhds (half_lt_self hD)
    (lt_add_of_pos_right D zero_lt_one))] with n en an cn dn
  intro P t ht v
  obtain ⟨l,r⟩ := en t ht
  have w : 0≤packetWidth n := by unfold packetWidth; positivity
  rw [unpairedGhost,add_div]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · split
    · subst v
      exact an _ dn (b n) t ht _ l
    · rw [norm_zero]; positivity
  · split
    · subst v
      exact cn _ dn (b n) t ht _ r
    · rw [norm_zero]; positivity

theorem unpaired_cont {P : FlightData n} (hd : 0<P.d)
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 P.g) u)) (J : ℕ) (v : Bool) :
    Continuous (fun t => unpairedGhost P J t v) := by
  have c (j : ℕ) : Continuous (fun t =>
      ghostError n v (flightPacket P j 0 t) (flightPacket P j 1 t)) :=
    ((flight_packet_cont hd hg j 0 _).sub (flight_packet_cont hd hg j 0 _)).add
      (flight_packet_cont hd hg j 1 _)
  unfold unpairedGhost
  split_ifs <;> exact Continuous.add (by first | apply c | exact continuous_const)
    (by first | apply c | exact continuous_const)

theorem unpaired_wall_limit {P : ∀ n,FlightData n} {T : ℝ} (hT : 0≤T) (J : ℕ)
    (h : ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ t ∈ Set.Icc 0 (T*n),
      ∀ v,‖unpairedGhost (P n) J t v‖≤C/(n*Real.sqrt (packetWidth n))) (v : Bool) :
    Tendsto (fun n : ℕ => ∫ t in Set.Icc 0 (T*n),‖unpairedGhost (P n) J t v‖) atTop (𝓝 0) := by
  obtain ⟨C,_,e⟩ := h
  have a := (tendsto_const_nhds (x:=C*T)).div_atTop (Real.tendsto_sqrt_atTop.comp packet_width_top)
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ a
  filter_upwards [e,eventually_gt_atTop 0] with n en hn
  have w := packet_width_pos hn
  have z := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Set.Icc 0 (T*n))
    (f:=fun t => ‖unpairedGhost (P n) J t v‖) isCompact_Icc.measure_lt_top
    (fun t ht => by rw [norm_norm]; exact en t ht v)
  rw [Real.volume_real_Icc_of_le (by positivity),sub_zero] at z
  exact (le_abs_self _).trans (z.trans_eq (by dsimp only [Function.comp_apply]; field_simp))

end
end SlabHeat3D
