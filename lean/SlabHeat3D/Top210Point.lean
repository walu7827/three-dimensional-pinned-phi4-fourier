import SlabHeat3D.Top210Static
import SlabHeat3D.Top210Cost
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (B : ℝ)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n

theorem omitted_bound210 {i : ℕ} (hn : 0<n) (hb : 0≤B) {c C D H G : ℝ}
    (hp : 1≤H) (scale : ε*Real.sqrt n≤H) (hc : 1≤C)
    (control : LayerControl U D c) (sch : SourceSchedule R₀ (fun _ => 1) D (i+2))
    (budget : SourceDegreeBudget ν 1 ε G (i+2))
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((2*(i+1)+4:ℕ):ℝ)+1)^4)≤1/10)
    (mat : ‖old203 U ν ε (i+1)‖≤C) (η : ℝ) (x : ComplexSlots J 2) :
    ‖omitted210 p a s B η x i‖≤
      Real.sqrt B*C*(3*growingMajorant (rate210 c) H i*Real.sqrt B)*layerSize x := by
  let d := timeSize (R₀ 0) (fun _ => 1)
  have dp : 0≤d := Real.sqrt_nonneg _
  have z := layer_size_nonneg x
  have t := (source_step_costs p zero_le_one a hn (η/n) s R₀ (fun _ => 1) x
    (mul_nonneg hb (Nat.cast_nonneg n)) control sch budget (Nat.succ_pos i) (Nat.lt_succ_self _)).2.1
  have mp : 0≤meanCost c R₀ d (layerSize x) (i+1) := by
    unfold meanCost
    have u := layer_factor_pos c (i+1+1)
    have v := later_product_nonneg R₀ (i+1)
    positivity
  have m : ‖mean210 p a s B η x i‖≤ε^i*(Real.sqrt B*meanCost c R₀ d (layerSize x) (i+1)) := by
    rw [mean210,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_left (t.trans
      (mul_le_mul_of_nonneg_right (source_time_scale hb n) mp)) (pow_nonneg a _)
  have r : d/Real.sqrt n≤Real.sqrt B := by
    rw [div_le_iff₀ (by positivity : 0<Real.sqrt n),←Real.sqrt_mul hb]
    exact time_size_le sch.first sch.mem (by simp)
  have cp := zero_le_one.trans hc
  have gp := growing_majorant_nonneg (rate210 c) (zero_le_one.trans hp) i
  exact (norm_add_le _ _).trans ((add_le_add m
    (static_bound210 p a s B hn hb control sch sm mat η x)).trans
    ((cost210 B c hn a hp scale dp z hc i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left r (by positivity)) (by positivity)) z)))

end
end SlabHeat3D.EulerSum
