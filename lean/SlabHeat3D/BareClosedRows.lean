import SlabHeat3D.BareRayTail
import SlabHeat3D.PairAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- Use R6's finite-shift four-line identity on a continuous wave
slice. No continuity in the frozen position is required. -/
private theorem approximate_row {f : Fn} (X : ℝ)
    (c : Continuous (fun k : SlabWave => f (X,k))) :
    ∃ K : ℝ,0≤K ∧ ∃ a : ℕ → Fn,RowApprox X K a f := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  let F := fun (z : PacketPoint) (_ _ : Bool) => f (X,z.2)
  choose P h using fun j : ℕ => spatial_density F (fun _ _ => c.comp continuous_snd)
    (fun _ => rfl) (by positivity : 0<1/((j:ℝ)+1))
  have e (j : ℕ) (k : SlabWave) : ‖f (X,k)-bareScalarBlock (P j) (X,k)‖≤1/((j:ℝ)+1) :=
    h j (X,k) false false
  refine ⟨|B|+1,by positivity,fun j => bareScalarBlock (P j),
    fun j => slab_symbol_continuous _ false false,?_,?_,?_⟩
  · intro j k
    have a := norm_add_le (f (X,k)) (bareScalarBlock (P j) (X,k)-f (X,k))
    rw [add_sub_cancel,norm_sub_rev] at a
    exact a.trans (add_le_add ((b k trivial).trans (le_abs_self B)) ((e j k).trans
      ((div_le_one (by positivity)).mpr (by simp))))
  · exact Eventually.of_forall fun k => tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (e j k))
        tendsto_one_div_add_atTop_nhds_zero_nat)
  · intro j
    obtain ⟨ι,u,T,_,v⟩ := spatial_blocks (m:=fun n => n+1) (P j) false false
    exact ⟨ι,u,T,v⟩

theorem bare_closed_rows {R : Bool → Bool → Fn}
    (c : ∀ a b,Continuous (fun k : SlabWave => R a b (X,k))) (i j : Fin 4) :
    Integrable (pairedProduct R X i j) freeLaw ∧
    pairedFour R X i j=∫ z,pairedProduct R X i j z ∂freeLaw := by
  choose K p f a using fun u v => approximate_row (f:=R u v) X (c u v)
  let M := ∑ u,∑ v,K u v
  have b (u v) : K u v≤M :=
    (single_le_sum (f:=K u) (fun t _ => p u t) (Finset.mem_univ v)).trans
      (single_le_sum (f:=fun i => ∑ j,K i j) (fun t _ => sum_nonneg fun j _ => p t j) (Finset.mem_univ u))
  refine paired_integral ((p true true).trans (b true true)) ?_ i j
  exact fun u v => ⟨f u v,(a u v).1,fun n k => ((a u v).2.1 n k).trans (b u v),(a u v).2.2⟩

end
end SlabHeat3D
