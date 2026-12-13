import SlabHeat3D.Crossing233Trace
import SlabHeat3D.ImpactPartition
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Q" => (fun x : Phase n M => (sigma (Prod.snd x):ℂ))

/-- The finite-time bracket in R25 (230), before velocity reversal.
The factor 1/2 is in the bound, not in the signed covariance. -/
def bracket230 (V : Mat) (t : ℝ) (i j : J) :=
  ∫ u in Ioc 0 t,faceTimeHessian V u i j

theorem bracket_test230 (t : ℝ) (x y : J → ℂ) :
    cPair (bracket230 W t) x y =
      ∫ u in Ioc 0 t,portTest (fullFaceTrace W) signedPorts 0 0 0 x y u := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have i (a' b') : Integrable (fun u => x a'*faceTimeHessian W u a' b'*y b') μ :=
    (((face_time_integrable p zero_le_one a s a' b').mono_set
      (show Ioc 0 t ⊆ Ioi 0 from Set.Ioc_subset_Ioi_self)).const_mul _).mul_const _
  have e (u : ℝ) : portTest (fullFaceTrace W) signedPorts 0 0 0 x y u =
      cPair (faceTimeHessian W u) x y := by
    simp [port_test_expand,portEntry,portPhase]
    rfl
  simp only [e,cPair,bracket230]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))]
  apply sum_congr rfl
  intro a' _
  rw [integral_finset_sum _ (fun b _ => i a' b)]
  simp only [μ,integral_mul_const,integral_const_mul]

theorem bracket_bound230 (t : ℝ) : PairBound (bracket230 W t) (1/2) := by
  intro x y
  rw [bracket_test230 p a s]
  have h := (full_face_energy p zero_le_one a s).test_bound (signed_ports_bound M)
    le_rfl le_rfl 0 x y
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ h.2)
  exact setIntegral_mono_set h.1.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ hx => hx.1)

theorem bracket_action230 (t : ℝ) (x : J → ℂ) :
    (fun i => ∑ j,bracket230 W t i j*x j)=signedRead W x 0 (Ioc 0 t) := by
  funext i
  simpa [cPair,Pi.single_apply,ite_mul,signedRead] using
    bracket_test230 p a s t (Pi.single i 1) x

theorem bracket_partition230 {d X T k ρ : ℝ} {w : Bool} {L : ℕ}
    (hw : ImpactWindows d X T w k L ρ) (hT : 0≤T) (hn : 0<n) (x : J → ℂ) :
    (fun i => ∑ j,bracket230 W (T*n) i j*x j) =
      signedRead W x 0 (outsideImpacts n T ρ (impactTime d X w k) L)+
      ∑ i ∈ Finset.range L,signedRead W x 0 (impactInterval n (impactTime d X w k i) ρ) := by
  rw [bracket_action230 p a s]
  apply add_right_cancel (b:=signedRead W x 0 (Ioi (T*n)))
  rw [←signed_read_partition p a s hw hT hn]
  funext i
  have ht := mul_nonneg hT (Nat.cast_nonneg n : (0:ℝ)≤n)
  have u := ((full_face_energy p zero_le_one a s).test_bound (signed_ports_bound M)
    le_rfl le_rfl 0 (Pi.single i 1) x).1
  have e := setIntegral_union
    (Set.disjoint_left.mpr (fun _ (h : _ ∈ Ioc 0 (T*n)) (j : _ ∈ Ioi (T*n)) =>
      (not_lt_of_ge h.2) j)) measurableSet_Ioi
    (u.mono_set Set.Ioc_subset_Ioi_self) (u.mono_set (Set.Ioi_subset_Ioi ht))
  rw [Set.Ioc_union_Ioi_eq_Ioi ht] at e
  exact e.symm

end
end SlabHeat3D
