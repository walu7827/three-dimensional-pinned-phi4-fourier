import SlabHeat3D.Local215Shift
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]

/-- A fixed expression has a common bound before evaluation on any slab. -/
private theorem poly215 (P : RealPoly211) {t : ℝ} (tp : 0<t) (L : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ (n M : ℕ) [NeZero M] (A : Matrix (SlabCoord (Site n M))
      (SlabCoord (Site n M)) ℝ),both215 distance215 (t/2) A L →
        both215 distance215 (t/2) (P.board A) D := by
  have hp := (half_pos tp).le
  induction P with
  | const c =>
    refine ⟨|c| *1,by positivity,fun n M _ A _ => ?_⟩
    exact (one215 (t:=t/2) self215).scale c
  | energy =>
    exact ⟨L*L,mul_self_nonneg _,fun _ _ _ _ h => (both215.mul triangle215 hp h h).neg⟩
  | first => exact ⟨Real.exp t*(2*(2*(1+1/(t/2)))^3),by positivity,fun _ _ _ _ _ => shift_rows215 tp false⟩
  | second => exact ⟨Real.exp t*(2*(2*(1+1/(t/2)))^3),by positivity,fun _ _ _ _ _ => shift_rows215 tp true⟩
  | add _ _ ih jh =>
    obtain ⟨D,dp,g⟩ := ih
    obtain ⟨E,ep,h⟩ := jh
    exact ⟨D+E,add_nonneg dp ep,fun n M _ A u => (g n M A u).add (h n M A u)⟩
  | mul _ _ ih jh =>
    obtain ⟨D,dp,g⟩ := ih
    obtain ⟨E,ep,h⟩ := jh
    exact ⟨D*E,mul_nonneg dp ep,fun n M _ A u =>
      both215.mul triangle215 hp (g n M A u) (h n M A u)⟩

/-- The rate and chart bound depend only on pinning. P and P₀ can
then be chosen independently, with their own constants. -/
theorem local_matrices215 {ν : ℝ} (p : 0<ν) :
    ∃ t>0,∃ H : ℝ,0≤H ∧ ∀ P Q : RealPoly211,∃ L : ℝ,0≤L ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
        let U := hartreeEnergyRoot n M p zero_le_one a s
        let A := board211 P Q (energyDriftMatrix U)ᵀ
        both215 slabDistance t U H ∧ both215 slabDistance t U⁻¹ H ∧
        both215 distance215 t (shortChart U) H ∧ both215 distance215 t (shortChart U⁻¹) H ∧
        both215 distance215 t A L ∧
        ∀ v : ℝ,both215 distance215 t (NormedSpace.exp (v • A)) (Real.exp (|v| *L)) := by
  obtain ⟨t,tp,R,rp,b⟩ := roots_decay215 p
  let D := (2*(1+1/(t/2)))^3
  let H := max R 2*(2*D)
  have hp : 0≤H := by unfold H D; positivity
  have dp : 0≤D := by unfold D; positivity
  have le : R*D≤H :=
    mul_le_mul (le_max_left _ _) (by linarith : D≤2*D) dp (rp.le.trans (le_max_left _ _))
  refine ⟨t/2,half_pos tp,H,hp,fun P Q => ?_⟩
  obtain ⟨E,ep,g⟩ := poly215 P tp H
  obtain ⟨F,fp,h⟩ := poly215 Q tp H
  refine ⟨E+F*H,by positivity,?_⟩
  intro n M _ ε a s
  let U := hartreeEnergyRoot n M p zero_le_one a s
  let C := (energyDriftMatrix U)ᵀ
  have u := fun i j => (b n M a s i j).1
  have w := fun i j => (b n M a s i j).2
  have c := drift_rows215 tp rp.le u
  have m := (g n M C c).add (both215.mul triangle215 (half_pos tp).le (h n M C c) c)
  exact ⟨(site_rows215 tp rp.le u).mono le,(site_rows215 tp rp.le w).mono le,
    chart_rows215 tp rp.le u,chart_rows215 tp rp.le w,m,
    fun v => both215.exp self215 triangle215 (half_pos tp).le (m.scale v)⟩

end
end SlabHeat3D.EulerSum
