import SlabHeat3D.EulerCircuit
import SlabHeat3D.EulerExpansion
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

variable [Fintype V] [Fintype I] [DecidableEq I] [Fintype E]

omit [DecidableEq I] in
private theorem entry_le_mass (f : Wave V I) (i : I) (m : Memory V I) :
    ‖f i m‖^2 ≤ mass f :=
  (single_le_sum (f:=fun t => ‖f i t‖^2) (fun _ _ => sq_nonneg _) (mem_univ m)).trans
    (single_le_sum (f:=fun j => ∑ t,‖f j t‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

/-- R11 §3 as used in R14 (120). The sum is over one site label per
vertex. Its bound pays for only the single trace, irrespective of the
number of repeated visits, parallel edges or loops. -/
theorem graph_bound [Nonempty V] {a b : E → V} (even : AllEven a b univ) (conn : Connected a b)
    {A : E → I → I → ℂ} {w : V → I → ℂ} {C : E → ℝ} {D : V → ℝ}
    (c : ∀ e,‖energyOp (A e)‖≤C e) (d0 : ∀ v,0≤D v) (d : ∀ v i,‖w v i‖≤D v) :
    ‖graphSum a b A w‖ ≤ (Fintype.card I:ℝ)*((∏ v,D v)*∏ e,C e) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨l,t,cover⟩ := circuit even conn x
  have p : 0≤(∏ v,D v)*∏ e,C e := mul_nonneg
    (prod_nonneg fun v _ => d0 v) (prod_nonneg fun e _ => (norm_nonneg _).trans (c e))
  rw [←trace_expansion t cover]
  refine (norm_sum_le _ _).trans ?_
  simpa only [card_univ,nsmul_eq_mul] using
    (sum_le_card_nsmul univ (fun i => ‖transfer a A w i ∅ x l i (blank V I)‖)
      ((∏ v,D v)*∏ e,C e) (fun i _ => by
        apply le_of_sq_le_sq _ p
        have h := transfer_mass t c d i ∅ (fun v => Or.inr (cover v))
        simpa only [unpaid,sdiff_empty] using
          (entry_le_mass _ i (blank V I)).trans h))

/-- The exact volume normalization in the centered covariance of (120).
Components are held fixed while the vertex labels run over the slab. -/
theorem slab_graph_bound [Nonempty V] {n M : ℕ} [NeZero M]
    {a b : E → V} (even : AllEven a b univ) (conn : Connected a b)
    {A : E → Site n M → Site n M → ℂ} {w : V → Site n M → ℂ} {C : E → ℝ} {D : V → ℝ}
    (c : ∀ e,‖energyOp (A e)‖≤C e) (d : ∀ v i,‖w v i‖≤D v) :
    ‖graphSum a b A w / (slabVolume n M : ℂ)‖ ≤ (∏ v,D v)*∏ e,C e := by
  have card : (Fintype.card (Site n M):ℝ)=slabVolume n M := by
    simp [Site,slabVolume,area,pow_two]
  have d0 (v) : 0≤D v := (norm_nonneg _).trans (d v 0)
  have h := graph_bound even conn c d0 d
  rw [card,mul_comm (slabVolume n M)] at h
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos slab_volume_pos]
  exact (div_le_iff₀ slab_volume_pos).mpr h

end
end EulerSum
end SlabHeat3D
