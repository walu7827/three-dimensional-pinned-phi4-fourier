import SlabHeat3D.SixthMiddle
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))

variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable (hl : 0<ℓ)

variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}

include scale hd aspect hl hg

/-- End of R14 §5. Keep the tests chosen from (118) and the true
middle reading. First take the size limsup for each fixed list. -/
theorem r14_sixth_middle (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,∀ᶠ n in atTop,Integrable
        (sixthIntegrand (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j) n)) ∧
      Tendsto (fun j => limsup
        (middleSixError (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  have hb := d.le.trans hB
  obtain ⟨β,inv,tracks⟩ := fixed_frequency_choice p a scale hl hd aspect g hg hb
  have step (l : List (FixedProduct (ℓ*B))) (r : ℝ) (hr : 0<r) :
      ∀ᶠ n in atTop,Integrable (sixthIntegrand (m:=m) p a g α δ B β l n) ∧
        middleSixError (m:=m) p a g α δ B β l n <
          ‖prescribedTest p ℓ α δ B-fixedSum l‖*weakCost p ℓ B+r := by
    obtain ⟨i,v⟩ := r14_128 p a scale hd aspect hl g hg ha d hB β l
    have u := v.norm
    rw [norm_zero] at u
    filter_upwards [physical_total_return p a scale hl hd aspect g hg ha d hB tracks l _
      (half_pos hr),i,u.eventually_lt_const (half_pos hr)] with n b j k
    obtain ⟨s,hn,_,_,m₀,e⟩ := b
    obtain ⟨t,w₀⟩ := sixth_substitution (α:=α) (δ:=δ) p a g hb β l s hn m₀ j
    refine ⟨t,w₀.trans_lt ((add_lt_add e k).trans_eq ?_)⟩
    rw [add_assoc,add_halves]
  refine ⟨β,inv,fun j => (step _ 1 one_pos).mono fun _ h => h.1,?_⟩
  apply size_then_test_limit _
    (fun j => ‖prescribedTest p ℓ α δ B-fixedSum (prescribedLists p ℓ α δ B j)‖*weakCost p ℓ B)
  · intro j n
    unfold middleSixError
    split <;> positivity
  · have t := ((tendsto_const_nhds (x:=prescribedTest p ℓ α δ B)).sub
      (prescribed_lists_tendsto p ℓ α δ B)).norm.mul_const (weakCost p ℓ B)
    simpa only [sub_self,norm_zero,zero_mul] using t
  · exact fun j r hr => (step _ r hr).mono fun _ h => h.2

end
end SlabHeat3D.EulerSum
