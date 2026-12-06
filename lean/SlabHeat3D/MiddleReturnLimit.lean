import SlabHeat3D.PhysicalTotalReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {ν ℓ T B : ℝ}

/-- Choose the entire approximation from the prescribed transport before
introducing any sequence of boards or any unknown microscopic quantity. -/
def prescribedLists (p : 0<ν) (ℓ α δ B : ℝ) :=
  Classical.choose (fixed_sum_approximation (prescribedTest p ℓ α δ B))

theorem prescribed_lists_tendsto (p : 0<ν) (ℓ α δ B : ℝ) :
    Tendsto (fun j => fixedSum (prescribedLists p ℓ α δ B j)) atTop
      (𝓝 (prescribedTest p ℓ α δ B)) :=
  Classical.choose_spec (fixed_sum_approximation (prescribedTest p ℓ α δ B))

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
  (p : 0<ν) (he : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
  (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
  (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)
local notation "w" => wrappedWindow g
local notation "read" => (fun n s => boardRead (U n s) (C₀ n s) ν (ε n) B)

variable {α δ : ℝ}
local notation "input" => (fun n s (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput (U n s) (w n) (α*ε n^2) δ B η β l)

include scale hl hr aspect hg in
/-- R13 (119), including the identification of the single microscopic
return on each sufficiently large board for every fixed finite test. -/
theorem middle_return_limit (ha : 0<α) (hd : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,0<n ∧ cMass (w n)=1 ∧
        let F := input n s β (prescribedLists p ℓ α δ B j)
        (∀ η,ReturnProjection (U n s) (C₀ n s) (F η) (B*n) (η/n)) ∧
        Integrable (read n s F)) ∧
      Tendsto (fun j => limsup
        (middleReturnError (m:=m) p he g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,h⟩ := fixed_frequency_choice p he scale hl hr aspect g hg (hd.le.trans hB)
  have a (j) := physical_total_return p he scale hl hr aspect g hg ha hd hB h
    (prescribedLists p ℓ α δ B j)
  refine ⟨β,inv,fun j => ?_,?_⟩
  · filter_upwards [a j 1 one_pos] with n b
    obtain ⟨s,hn,hu,e,i,_⟩ := b
    exact ⟨s,hn,hu,e,i⟩
  · apply size_then_test_limit _
      (fun j => ‖prescribedTest p ℓ α δ B-fixedSum (prescribedLists p ℓ α δ B j)‖*weakCost p ℓ B)
    · intro j n
      unfold middleReturnError
      split
      · exact norm_nonneg _
      · exact le_rfl
    · have t := ((tendsto_const_nhds (x:=prescribedTest p ℓ α δ B)).sub
        (prescribed_lists_tendsto p ℓ α δ B)).norm.mul_const (weakCost p ℓ B)
      simpa only [sub_self,norm_zero,zero_mul] using t
    · intro j r rp
      filter_upwards [a j r rp] with n b
      obtain ⟨_,_,_,_,_,e⟩ := b
      exact e

end
end SlabHeat3D
