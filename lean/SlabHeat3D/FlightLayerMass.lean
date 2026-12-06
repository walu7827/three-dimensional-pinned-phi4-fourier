import SlabHeat3D.PhysicalFlight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- The *uncut* potential from the equation after (46) has summable mass. -/
theorem open_layer_total_mass {ν E : ℝ} (hν : 0<ν) (hE : 3*E<ν^4) :
    ∃ H : ℝ,0≤H ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (he : 0≤ε) (_ : ε≤E)
      (hs : 3*ε<ν^4),(∑ l : Fin (n+1),‖openLayerContrast hν he hs n M l.val‖)≤H*ε := by
  obtain ⟨α,ha,C,hC,e⟩ := physical_hartree_boundary_layer hν (by norm_num : (0:ℝ)≤1) hE
  refine ⟨C*(2/(1-Real.exp (-α))^2),by positivity,?_⟩
  intro n M inst ε he hb hs
  calc
    _ ≤ ∑ l : Fin (n+1),C*ε*Real.exp (-α*(min l.val (n-l.val):ℕ)) := by
      apply sum_le_sum
      intro l _
      rw [openLayerContrast,layerContrast,dif_pos (Nat.le_of_lt_succ l.isLt),
        Complex.norm_real,Real.norm_eq_abs]
      exact e n M ε he hb (l,0)
    _ ≤ C*ε*(2/(1-Real.exp (-α))^2) := by
      rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun r => Real.exp (-α*(min r (n-r):ℕ)))]
      exact mul_le_mul_of_nonneg_left (two_face_weight_sum ha n) (mul_nonneg hC he)
    _ = _ := by ring

theorem transverse_row_length (p : Face M) (z : ℂ) :
    cLength (fun x => z*transverseWave p x)=‖z‖ := by
  have a (x : Face M) : ‖transverseWave p x‖=1/(M:ℝ) := by
    simp [transverseWave,faceCharacter,AddChar.norm_apply]
  unfold cLength cMass
  simp only [norm_mul,a,sum_const,card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul]
  push_cast
  have hm : (M:ℝ)≠0 := by exact_mod_cast NeZero.ne M
  convert Real.sqrt_sq (norm_nonneg z) using 1
  congr 1
  field_simp

theorem flight_lift_length_le (p : Face M) (q : N → ℂ) :
    cLength (flightLift p q)≤∑ l,‖q l‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  rw [cMass,Fintype.sum_prod_type]
  apply le_trans _ (sum_sq_le_sq_sum_of_nonneg (fun l _ => norm_nonneg (q l)))
  apply sum_le_sum
  intro l _
  exact le_of_eq ((c_length_sq (fun x => q l*transverseWave p x)).symm.trans
    (congrArg (fun y : ℝ => y^2) (transverse_row_length p (q l))))

end
end SlabHeat3D
