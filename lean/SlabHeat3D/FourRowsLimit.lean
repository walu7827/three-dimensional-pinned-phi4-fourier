import SlabHeat3D.FrozenEntry
import SlabHeat3D.FourGridIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

theorem four_rows_limit {A B C D : ∀ n,Site n (m n) → Site n (m n) → ℂ}
    {f g p r : PacketPoint → ℂ} (hm : Tendsto m atTop atTop)
    (a : HasRows A f) (b : HasRows B g) (c : HasRows C p) (d : HasRows D r) :
    Continuous (localFour f g p r) ∧
    Tendsto (fun n => fourMean (Function.uncurry (A n)) (Function.uncurry (B n))
      (Function.uncurry (C n)) (Function.uncurry (D n))) atTop
      (𝓝 (∫ X in (0:ℝ)..1,localFour f g p r X)) := by
  obtain ⟨H,K,ka,sa,za,ca⟩ := row_control a
  obtain ⟨_,L,kb,_,_,cb⟩ := row_control b
  obtain ⟨_,P,kc,_,_,cc⟩ := row_control c
  obtain ⟨_,R,kd,_,_,cd⟩ := row_control d
  have e (X) : localFour f g p r X=∑ h ∈ H,localCoefficient f X h*localCoefficient g X h*
      localCoefficient p X h*localCoefficient r X h :=
    tsum_eq_sum fun h w => by rw [za X h w]; simp
  have cont : Continuous (localFour f g p r) := by
    simp_rw [funext e]
    exact continuous_finset_sum _ fun h _ => (((ca h).mul (cb h)).mul (cc h)).mul (cd h)
  let F := fun n q => ∑ h ∈ H,followStep A h n q*followStep B h n q*
    followStep C h n q*followStep D h n q
  have meas (n) : AEStronglyMeasurable (F n) frameLaw := by
    let G := fun x : Site n (m n) => ∑ h ∈ H,
      let y := x+wrapStep n (m n) h
      A n x y*B n x y*C n x y*D n x y
    exact ((Measurable.of_discrete (f:=G)).comp frame_address_measurable).aestronglyMeasurable
  have bound (n q) : ‖F n q‖≤∑ _h ∈ H,|K| * |L| * |P| * |R| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
    simp only [norm_mul,followStep]
    gcongr
    · exact (ka _ _ _).trans (le_abs_self _)
    · exact (kb _ _ _).trans (le_abs_self _)
    · exact (kc _ _ _).trans (le_abs_self _)
    · exact (kd _ _ _).trans (le_abs_self _)
  have lim : ∀ᵐ q ∂frameLaw,Tendsto (fun n => F n q) atTop (𝓝 (localFour f g p r q.2.1)) := by
    filter_upwards [frame_interior] with q h
    have v := Ioo_subset_Ico_self h.1
    rw [e]
    exact tendsto_finset_sum _ fun i _ =>
      (((frozen_entry hm a i q v).mul (frozen_entry hm b i q v)).mul
        (frozen_entry hm c i q v)).mul (frozen_entry hm d i q v)
  refine ⟨cont,?_⟩
  rw [←position_integral cont]
  refine (tendsto_integral_of_dominated_convergence _ meas
    (integrable_const _) (fun n => ae_of_all _ (bound n)) lim).congr' ?_
  filter_upwards [wrap_injective hm H] with n hn
  exact (four_grid_integral H hn (A n) (B n) (C n) (D n) (sa n)).symm

end
end SlabHeat3D
