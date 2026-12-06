import SlabHeat3D.Haar205Compare
import SlabHeat3D.Haar205Even
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν δ : ℝ}
local notation "Fn" => PacketPoint → ℂ
variable {f g : Fn}

theorem link_near205 (p : 0<ν) (t : ℝ) (d : 0<δ) :
    ∀ᶠ s in 𝓝 t,∀ k,‖link205 ν s (0,k)-link205 ν t (0,k)‖≤δ := by
  let L : C(ℝ × SlabWave,ℂ) := ⟨_,link_cont205 p⟩
  filter_upwards [L.curry.continuous.continuousAt (x:=t) (Metric.ball_mem_nhds _ d)] with s hs k
  rw [←dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f:=L.curry s) (g:=L.curry t) k).trans
    (show dist (L.curry s) (L.curry t)<δ from hs).le

private theorem slice_cont205 (p : 0<ν) (t : ℝ) : Continuous (h205 ν t) := by
  have l := (cube_sum205 (f:=link205 ν t) (link_cont205 p).curry_right
    (by positivity) (link_bound205 p t) 0).norm
  unfold h205 haarCube205
  apply continuous_tsum _ l
  · intro h k
    simp only [norm_mul,wave_unit205,one_mul,le_refl]
  · intro h
    unfold stepWave
    fun_prop

theorem h_cont205 (p : 0<ν) : Continuous (fun x : ℝ × SlabWave => h205 ν x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,k⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let A := 1/ν^2
  have a : 0<A := by unfold A; positivity
  let δ := ε/2/(4*A^2)
  have d : 0<δ := by unfold δ; positivity
  have u : Tendsto Prod.fst (𝓝 (t,k)) (𝓝 t) := continuous_fst.continuousAt
  have v : Tendsto (fun x : ℝ × SlabWave => h205 ν t x.2) (𝓝 (t,k)) (𝓝 (h205 ν t k)) :=
    ((slice_cont205 p t).comp continuous_snd).continuousAt
  filter_upwards [u.eventually (link_near205 p t d),
    Metric.tendsto_nhds.mp v (ε/2) (by positivity)] with x hx hy
  refine (dist_triangle _ (h205 ν t x.2) _).trans_lt ?_
  have b : dist (h205 ν x.1 x.2) (h205 ν t x.2)≤ε/2 := by
    rw [dist_eq_norm]
    refine (haar_error205 a.le d.le (link_cont205 p).curry_right (link_cont205 p).curry_right
      (link_bound205 p x.1) (link_bound205 p t) hx x.2).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  exact (add_lt_add_of_le_of_lt b hy).trans_eq (add_halves ε)

end
end SlabHeat3D.EulerSum
