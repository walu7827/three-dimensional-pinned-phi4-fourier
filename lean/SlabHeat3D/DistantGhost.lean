import SlabHeat3D.FlightEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

private theorem fourth_width (n : ℕ) : packetWidth n^4=(n:ℝ)^3 := by
  rw [packetWidth,←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

private theorem distant_decay (hn : 0<n) {δ C x : ℝ} (hp : 0<δ) (hc : 0≤C)
    (hx : δ*n≤|x|) :
    C/Real.sqrt (packetWidth n)/(1+|x|/packetWidth n)^4≤
      (C/δ^4)/(n*Real.sqrt (packetWidth n)) := by
  have w := packet_width_pos hn
  have a : δ*n/packetWidth n≤1+|x|/packetWidth n :=
    (div_le_div_of_nonneg_right hx w.le).trans (le_add_of_nonneg_left zero_le_one)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) a 4)).trans_eq
  rw [div_pow,fourth_width]
  field_simp

def packetGhost (P : FlightData n) (j : ℕ) (v : Bool) (t : ℝ) :=
  ghostError n v (flightPacket P j 0 t) (flightPacket P j 1 t)

private theorem distant_sample {a D T δ : ℝ} (ha : 0<a) (hT : 0≤T) (hp : 0<δ)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (j l : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ d ∈ Set.Icc a D,∀ b : ℝ,
      let P : FlightData n := ⟨d,s,k,b,g⟩
      ∀ t ∈ Set.Icc 0 (T*n),∀ r h : ℝ,|h|≤1 → δ*n≤|r-flightCenter P j t| →
        ‖flightPacket P j l t (r+h)‖≤C/(n*Real.sqrt (packetWidth n)) := by
  obtain ⟨C,hC,e⟩ := flight_envelope (D:=D) g hg s k ha hT j l 4
  refine ⟨C*(1+1)^4/δ^4,by positivity,?_⟩
  filter_upwards [e,eventually_gt_atTop 0,packet_width_top.eventually (eventually_ge_atTop 1)]
    with n en hn hw
  intro d hd b P t ht r h hh hx
  exact (en d hd b t ht (r+h)).trans ((nearby_envelope hw hC hh 4).trans
    (distant_decay hn hp (by positivity) hx))

theorem distant_ghost_bound {a D T δ : ℝ} (ha : 0<a) (hT : 0≤T) (hp : 0<δ)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) (k : ℝ) (j : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ d ∈ Set.Icc a D,∀ b : ℝ,
      let P : FlightData n := ⟨d,s,k,b,g⟩
      ∀ t ∈ Set.Icc 0 (T*n),∀ v,δ*n≤|wallRow n v-flightCenter P j t| →
        ‖packetGhost P j v t‖≤C/(n*Real.sqrt (packetWidth n)) := by
  obtain ⟨A,ha',u⟩ := distant_sample (D:=D) ha hT hp g hg s k j 0
  obtain ⟨B,hb',w⟩ := distant_sample (D:=D) ha hT hp g hg s k j 1
  refine ⟨A+A+B,by positivity,?_⟩
  filter_upwards [u,w] with n un wn
  intro d hd b P t ht v hv
  have e : |waveSign v|≤1 := by cases v <;> simp [waveSign]
  have f := un d hd b t ht _ (waveSign v) e hv
  have a₀ := un d hd b t ht _ 0 (by simp) hv
  have b₀ := wn d hd b t ht _ 0 (by simp) hv
  rw [add_zero] at a₀ b₀
  rw [add_div,add_div]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add f a₀)) b₀)

end
end SlabHeat3D
