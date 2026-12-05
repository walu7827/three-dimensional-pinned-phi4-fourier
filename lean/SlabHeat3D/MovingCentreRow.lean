import SlabHeat3D.MovingFrameGrid
import SlabHeat3D.PhysicalEnvelope
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- The endpoint of a reflected ray generally lies between rows.
Choose a row only for applying the finite-translation frame estimate. -/
theorem moving_centre_row {b : ℕ → ℝ} {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => b n/n) atTop (𝓝 X)) :
    ∃ r : ∀ n,Fin (n+1),
      Tendsto (fun n : ℕ => ((r n).val:ℝ)/n) atTop (𝓝 X) ∧
      ∀ᶠ n in atTop,|b n-(r n).val|≤1 := by
  let r (n : ℕ) := cellIndex (n+1) (b n/((n:ℝ)+1))
  have h := packet_center_ratio hb
  have close : ∀ᶠ n in atTop,|b n-(r n).val|≤1 := by
    filter_upwards [h.eventually (Ioo_mem_nhds hx.1 hx.2)] with n hn
    have a : 0<(n:ℝ)+1 := by positivity
    have v := cell_index_value (d := n+1) (x := b n/((n:ℝ)+1)) ⟨hn.1.le,hn.2⟩
    rw [Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ a.ne'] at v
    unfold r
    rw [v,abs_le]
    have u := Nat.floor_le ((div_pos_iff_of_pos_right a).mp hn.1).le
    have w := Nat.lt_floor_add_one (b n)
    constructor <;> linarith
  refine ⟨r,?_,close⟩
  have e : Tendsto (fun n : ℕ => (b n-(r n).val)/n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [close] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
  simpa only [sub_div,sub_sub_cancel,sub_zero] using hb.sub e

/-- The phase is handled separately. Only the slowly varying envelope
can be rounded, with vanishing error in the whole normal vector. -/
theorem moving_envelope_error (g : 𝓢(ℝ,ℂ)) {b : ℕ → ℝ} {r : ∀ n,Fin (n+1)}
    (close : ∀ᶠ n in atTop,|b n-(r n).val|≤1) :
    Tendsto (fun n => cLength (openPacket g n (r n).val-openPacket g n (b n))) atTop (𝓝 0) := by
  let D := SchwartzMap.seminorm ℝ 0 1 g
  have d : 0≤D := apply_nonneg _ _
  have t : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(D/packetWidth n)^2) atTop (𝓝 0) := by
    have v := packet_mesh_cost.const_mul (D^2)
    rw [mul_zero] at v
    exact v.congr fun n => by rw [div_pow]; ring
  apply packet_small_of_uniform t
  filter_upwards [close,packet_width_top.eventually (eventually_ge_atTop 1)] with n h w
  intro i
  have p : 0<packetWidth n := zero_lt_one.trans_le w
  have a : 1≤Real.sqrt (packetWidth n) := (Real.one_le_sqrt).mpr w
  simp only [Pi.sub_apply,openPacket,layerSample,←sub_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_self (norm_nonneg _) a).trans
  apply (envelope_lipschitz g _ _).trans
  rw [←sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos p,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right d h) p.le

end
end SlabHeat3D
