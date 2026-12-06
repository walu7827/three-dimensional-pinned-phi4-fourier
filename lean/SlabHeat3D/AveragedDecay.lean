import SlabHeat3D.FourRecordLimit
import SlabHeat3D.NativeRecordDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- Position is averaged before the time tail is estimated in R6. -/
def averagedFour (ν ℓ l q u : ℝ) :=
  ∫ X in (0:ℝ)..1,fourCosIntegral ν u ℓ l q X

private theorem witness_scale {ℓ : ℝ} (h : 0≤ℓ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(√(ℓ/n))^2) atTop (𝓝 ℓ) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have a : 0<(n:ℝ) := by exact_mod_cast hn
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- Transfer R5 (41) at each fixed u. Since (53) is independent
of the approximating sequence, one admissible aspect ratio suffices.
The finite-board comparison is used only after u ≤ n. -/
theorem averaged_four_decay {ν : ℝ} (p : 0<ν) :
    ∃ C : ℝ,0<C ∧ ∀ ℓ : ℝ,0≤ℓ → ∀ l q u : ℝ,0≤u →
      ‖averagedFour ν ℓ l q u‖≤C*((1+u)^(-(7/6):ℝ)+(1+u)^(-(7/3):ℝ)) := by
  obtain ⟨E,C,hE,_,hc,b⟩ := native_record_decay p zero_le_one zero_le_one
  refine ⟨C,hc,?_⟩
  intro ℓ hℓ l q u hu
  let ε := fun n : ℕ => √(ℓ/n)
  let m := fun n : ℕ => n+1
  have he (n) : 0≤ε n := Real.sqrt_nonneg _
  have t : Tendsto ε atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      ((tendsto_const_nhds (x:=ℓ)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).sqrt
  have v : Tendsto (fun n : ℕ => shortContractionCost ν*(1+u)*
      (ε n+√(1/((n:ℝ)+1)))) atTop (𝓝 0) := by
    simpa using (t.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt).const_mul
      (shortContractionCost ν*(1+u))
  apply le_of_forall_pos_le_add
  intro δ d
  have a := (four_record_limit p hu ε m he (witness_scale hℓ) (tendsto_add_atTop_nat 1) l q).2
    (δ/2) (half_pos d)
  obtain ⟨n,⟨hs,r⟩,small,large,err⟩ :=
    (a.and ((t.eventually (gt_mem_nhds hE)).and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop u)).and
        (v.eventually (gt_mem_nhds (half_pos d)))))).exists
  have g := b n (m n) (by simp [m]) (ε n) (he n) small.le hs (l*ε n^2/q) u hu
    (by simpa using large)
  have s := short_contraction_distance (n:=n) (M:=m n) p (he n) hs (l*ε n^2/q) hu
  dsimp only at g r
  have e {x y z : ℂ} {B : ℝ} (a : ‖x‖≤B) (b : ‖x-y‖≤δ/2) (c : ‖y-z‖<δ/2) :
      ‖z‖≤B+δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub z y x
    rw [norm_sub_rev z y,norm_sub_rev y x] at h
    have j := norm_sub_le_norm_sub_add_norm_sub z x 0
    rw [sub_zero,sub_zero] at j
    linarith
  exact e g (s.trans err.le) r

end
end SlabHeat3D
