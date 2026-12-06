import SlabHeat3D.Bulk205Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ν R : ℝ} (p : 0<ν)
set_option quotPrecheck false
local notation "W" => Sample205 ν R
local notation "L" => comap (fun u : W => u.ε) (𝓝 0)
local notation "dₛ" => fun u : W => @depth205 u.n u.M
local notation "dₚ" => fun u : W => @phaseDepth205 u.n u.M
local notation "U" => fun u : W => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s
local notation "V" => fun u : W => bareRoot ν u.n u.M
local notation "D" => fun u : W => (energyDriftMatrix (U u))ᵀ
local notation "J₀" => fun u : W => (bareSpin (n:=u.n) (M:=u.M) ν)ᵀ
local notation "P" => fun u : W => propMatrix192 (U u) u.t
local notation "Q" => fun u : W => NormedSpace.exp (u.t • J₀ u)

theorem select205 (b : Bool) :
    Approx205 L dₛ dₚ (fun _ => pick205 b) (fun _ => pick205 b) :=
  approx_exact205 1 zero_le_one 0 (Eventually.of_forall fun _ =>
    ⟨pick_match205 b,pick_norm205 b,pick_norm205 b⟩)

include p in
theorem reading205 (b : Bool) :
    Approx205 L dₛ dₚ (fun u => siteReadingRow (U u)⁻¹ b) (fun u => siteReadingRow (V u)⁻¹ b) := by
  cases b
  · simp only [(rows205 _).1]
    exact (backward205 p).mul (select205 false)
  · simp only [(rows205 _).2]
    exact select205 true

theorem drift_approx205 : Approx205 L dₚ dₚ D J₀ := by
  have dr : Approx205 L dₚ dₚ (fun _ => mom204 (Matrix.diagonal friction)) (fun _ => 0) :=
    approx_exact205 2 (by norm_num) 0 (Eventually.of_forall fun _ =>
      ⟨drag_match205,drag_norm205,by norm_num⟩)
  have up := (((select205 (ν:=ν) (R:=R) false).tr.mul forward205).mul (select205 true))
  have lo := (((select205 (ν:=ν) (R:=R) true).tr.mul forward205).mul (select205 false))
  have z := (up.add ((lo.add dr).scale (fun _ => -1) 1 zero_le_one (fun _ => by norm_num))).tr
  simpa only [(blocks205 _).1,(blocks205 _).2,neg_one_smul,add_zero,up204,low204,mom204,
    fromBlocks_add,fromBlocks_neg,neg_zero,zero_add,energyDriftMatrix,bareSpin] using z

theorem flow_approx205 : Approx205 L dₚ dₚ P Q := by
  have q := (drift_approx205 (ν:=ν) (R:=R)).scale (fun u => u.t) |R| (abs_nonneg _)
    (fun u => by rw [Real.norm_eq_abs,abs_of_nonneg u.ht.1]; exact u.ht.2.trans (le_abs_self _))
  simpa only [propMatrix192,coefficient_exp192] using q.exp

end
end SlabHeat3D.EulerSum
