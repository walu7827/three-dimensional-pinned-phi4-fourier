import SlabHeat3D.InteriorRay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

theorem finite_row_bound {A : ℕ → ℝ → Prop} {f : ℕ → ℕ → ℝ → ℂ}
    {w : ℕ → ℝ} (S : Finset ℕ)
    (h : ∀ i ∈ S,∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r,A n r → ‖f i n r‖≤C*w n) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r,A n r → ‖∑ i ∈ S,f i n r‖≤C*w n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨C,hC,c⟩ := h i (mem_insert_self _ _)
    obtain ⟨B,hB,b⟩ := ih (fun l hl => h l (mem_insert_of_mem hl))
    refine ⟨C+B,add_nonneg hC hB,?_⟩
    filter_upwards [c,b] with n cn bn
    intro r hr
    rw [sum_insert hi,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (cn r hr) (bn r hr))

private theorem far_row_scale (hn : 0<n) {C x δ : ℝ} (hc : 0≤C) (hp : 0<δ)
    (hx : δ*n≤|x|) :
    C/Real.sqrt (packetWidth n)/(1+|x|/packetWidth n)^2≤(C/δ^2)*packetRowScale n := by
  have w := packet_width_pos hn
  have e : packetWidth n^4=(n:ℝ)^3 := by
    rw [packetWidth,←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have a : δ*n/packetWidth n≤1+|x|/packetWidth n :=
    (div_le_div_of_nonneg_right hx w.le).trans (le_add_of_nonneg_left zero_le_one)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) a 2)).trans_eq
  unfold packetRowScale
  field_simp
  rw [e]

variable {d b t : ℕ → ℝ} {s : Bool} {k D X T : ℝ} {j : ℕ}
    (h : InteriorRay d b t s k j D X T) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (fun n => (FlightData.mk (n:=n) (d n) s k (b n) g))
include h hg

theorem InteriorRay.distant_rows (i l : ℕ) {δ : ℝ} (hp : 0<δ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r x : ℝ,|x|≤1 →
      δ*n≤|r-flightCenter (P n) i (t n)| →
      ‖flightPacket (P n) i l (t n) (r+x)‖≤C*packetRowScale n := by
  obtain ⟨_,_,a⟩ := h.bounds
  obtain ⟨C,hC,e⟩ := flight_envelope (D:=D+1) g hg s k (half_pos h.pos)
    (by positivity : 0≤|T|+1) i l 2
  refine ⟨C*(1+1)^2/δ^2,by positivity,?_⟩
  filter_upwards [a,e,packet_width_top.eventually (eventually_ge_atTop 1)] with n hn en hw
  intro r x hx hr
  exact (en _ hn.2.1 (b n) _ hn.2.2.1 (r+x)).trans
    ((nearby_envelope hw hC hx 2).trans (far_row_scale hn.1 (by positivity) hp hr))

theorem InteriorRay.train_sup (J l : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r : ℝ,
      ‖flightTrain (P n) J l (t n) r‖≤C*(Real.sqrt (packetWidth n))⁻¹ := by
  obtain ⟨_,_,a⟩ := h.bounds
  have e := finite_row_bound (A:=fun _ _ => True)
    (f:=fun i n r => flightPacket (P n) i l (t n) r)
    (w:=fun n => (Real.sqrt (packetWidth n))⁻¹) (Finset.range (J+1))
  suffices u : ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r : ℝ,True →
      ‖flightTrain (P n) J l (t n) r‖≤C*(Real.sqrt (packetWidth n))⁻¹ by simpa using u
  apply e
  intro i _
  obtain ⟨C,hC,z⟩ := flight_envelope (D:=D+1) g hg s k (half_pos h.pos)
    (by positivity : 0≤|T|+1) i l 0
  refine ⟨C,hC,?_⟩
  filter_upwards [a,z] with n hn zn
  intro r _
  simpa only [pow_zero,inv_one,mul_one,div_eq_mul_inv] using zn _ hn.2.1 (b n) _ hn.2.2.1 r

end
end SlabHeat3D
