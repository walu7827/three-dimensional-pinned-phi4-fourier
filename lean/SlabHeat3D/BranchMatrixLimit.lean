import SlabHeat3D.BranchPairLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

theorem normalized_hs_difference (A B : J → J → ℂ) :
    normalizedHSSq (fun i j => B i j-A i j)=normalizedHSSq B+normalizedHSSq A-
      2*(normalizedHSPair A B).re := by
  have e (x y : ℂ) : ‖y-x‖^2=‖y‖^2+‖x‖^2-2*(conj x*y).re := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,mul_comm (conj x)]
    simp only [Complex.normSq_eq_norm_sq]
  simp only [normalizedHSSq,cMass,e,sum_sub_distrib,sum_add_distrib,←mul_sum,
    normalizedHSPair,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  ring

variable {ι : Type*} [Fintype ι] {a : PacketPoint → ℂ} {P : ι → SlabMode}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- R12 §5, before symmetry projections. For the finite translation
representation of the two branches, the actual cell-averaged synthesis
matrix differs by o(1) in normalized HS norm. -/
theorem branch_matrix_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (ha : Continuous a)
    (hp : ∀ x,x.1 ∈ Icc (0:ℝ) 1 → slabSymbol P x=branchMatrix a x) :
    Tendsto (fun n => normalizedHSSq (fun i j =>
      packetMatrix (wrappedWindow g n) (packetSample (M:=m n) a) i j-
        slabQuantize P i j)) atTop (𝓝 0) := by
  have t := (branch_hs_limit g hg hm ha hp).2
  have r := (Complex.continuous_re.tendsto _).comp (branch_pair_limit g hg hm ha hp)
  rw [Complex.ofReal_re] at r
  have l := (t.const_add (2*symbolEnergy a)).sub (r.const_mul 2)
  rw [show 2*symbolEnergy a+2*symbolEnergy a-2*(2*symbolEnergy a)=0 by ring] at l
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (sum_nonneg fun _ _ => c_mass_nonneg _) slab_volume_pos.le) ?_ l
  filter_upwards [wrapped_unit g hg] with n hn
  rw [normalized_hs_difference]
  have h := (packet_matrix_hs (M:=m n) hn (packet_mem (packet_sample_cont ha))).trans
    (packet_sample_energy ha)
  have b := (div_le_iff₀ (slab_volume_pos (n:=n) (M:=m n))).mpr
    (h.trans_eq (mul_comm _ _))
  exact sub_le_sub (add_le_add b le_rfl) le_rfl

end
end SlabHeat3D
