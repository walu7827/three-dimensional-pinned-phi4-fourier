import SlabHeat3D.ImpactSeparation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

private theorem away_decay (hn : 0<n) {δ C x : ℝ} (hp : 0<δ) (hc : 0≤C)
    (hx : δ*n≤|x|) :
    C/Real.sqrt (packetWidth n)/(1+|x|/packetWidth n)≤
      (C/δ)*(Real.sqrt (packetWidth n)/n) := by
  have w := packet_width_pos hn
  have a : δ*n/packetWidth n≤1+|x|/packetWidth n :=
    (div_le_div_of_nonneg_right hx w.le).trans (le_add_of_nonneg_left zero_le_one)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) a).trans_eq
  field_simp
  rw [Real.sq_sqrt w.le]

variable {d b : ℕ → ℝ} {D X T k ρ : ℝ} (hD : 0<D)
    (hd : Tendsto d atTop (𝓝 D)) (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
    (s : Bool) (hk : Real.sin k≠0) (g : 𝓢(ℝ,ℂ)) (J : ℕ)
    (stop : normalTravel D k*T<firstSpan (firstWall s k) X+J) (hp : 0<ρ)
local notation "P" => (fun n => FlightData.mk (n:=n) (d n) s k (b n) g)
local notation "away" => (fun n => awayFromFace n T ρ (impactTime D X s k) (firstWall s k) J)
include hD hd hx hb hk stop hp

/-- One power in (47) already suffices here. The square integrated
over physical time costs O(w/n) because each transverse row has norm one. -/
theorem train_away_bound (hT : 0≤T) (hg : HasCompactSupport (fun x : ℝ => (𝓕 g) x)) (v : Bool) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ t ∈ away n v,
      ‖flightTrain (P n) J 1 t (wallRow n v)‖≤C*(Real.sqrt (packetWidth n)/n) := by
  obtain ⟨δ,hδ,u⟩ := impact_separation hD hd hx hb s hk g J stop hp
  apply finite_row_bound (A:=fun n t => t ∈ away n v)
    (f:=fun i n t => flightPacket (P n) i 1 t (wallRow n v))
    (w:=fun n => Real.sqrt (packetWidth n)/n) (Finset.range (J+1))
  intro i hi
  obtain ⟨C,hC,c⟩ := flight_envelope (D:=D+1) g hg s k (half_pos hD) hT i 1 1
  refine ⟨C/δ,div_nonneg hC hδ.le,?_⟩
  filter_upwards [c,u,eventually_gt_atTop 0,hd.eventually
    (Icc_mem_nhds (half_lt_self hD) (lt_add_one D))] with n cn un np dn
  intro t ht
  have z := cn (d n) dn (b n) t ht.1 (wallRow n v)
  rw [pow_one] at z
  exact z.trans (away_decay np hδ hC (un v t ht i (Nat.le_of_lt_succ (mem_range.mp hi))))

omit hD hd hx hb hk stop hp in
theorem integrated_away_scale (B C : ℝ) :
    Tendsto (fun n : ℕ => B*n*(C*(Real.sqrt (packetWidth n)/n))^2) atTop (𝓝 0) := by
  have a := (packet_relative_width.mul packet_layers_ratio).const_mul (B*C^2)
  rw [zero_mul,mul_zero] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_pow,div_pow,Real.sq_sqrt (packet_width_pos hn).le]
  have p : (0:ℝ)<n := by positivity
  field_simp

end
end SlabHeat3D
