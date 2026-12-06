import SlabHeat3D.Macro190Return
import SlabHeat3D.Macro190Density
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
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "N₀" => fun n : ℕ => (ε n:ℂ)^2*((n:ℂ)+1)

def middle190Error (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (W n s) ν (ε n))-
      prescribedBathGap p ℓ α δ B-
      N₀ n*(∫ x in Icc 0 B,macroLong n (time190 (m:=m) p a g α δ B β l n) x)‖
  else 0

private theorem triangle190 (b w t u v : ℂ) :
    ‖b-w*v‖≤‖b-w*(t+u)‖+(‖w*u‖+‖w*(t-v)‖) := by
  conv_lhs => rw [show b-w*v=b-w*(t+u)+(w*u+w*(t-v)) by ring]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))

include scale hd aspect hg hl in
theorem step190 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (tracks : ∀ u,TracksProduct (m:=m) p a hl g u (β u))
    (l : List (FixedProduct (ℓ*B))) :
    Macro188 B (time190 (m:=m) p a g α δ B β l) ∧
      ∀ r : ℝ,0<r → ∀ᶠ n in atTop,middle190Error (m:=m) p a g α δ B β l n <
        ‖prescribedTest p ℓ α δ B-fixedSum l‖*weakCost p ℓ B+r := by
  have h := r21_188 p a scale hd aspect g hg hl ha d hB β inv l
  obtain ⟨i,v⟩ := return190 p a scale hd aspect g hg hl ha d hB β inv tracks l
  have t := ((prefactor128 a scale).mul i.2).norm.add (prefactor190 a scale h)
  rw [mul_zero,norm_zero,add_zero] at t
  refine ⟨h,fun r hr => ?_⟩
  filter_upwards [fourth_boards p a scale,v _ (half_pos hr),
    t.eventually_lt_const (half_pos hr)] with n b u w
  have k := add_lt_add u w
  rw [add_assoc,add_halves] at k
  refine lt_of_le_of_lt ?_ k
  simp only [middle190Error,middle148Error,lower154,time190,dif_pos b.1]
  exact triangle190 _ _ _ _ _

include scale hd aspect hg hl in
/-- R21 (188) and (190) on the very same prescribed inputs. The
eventual estimate witnesses boundedness for each size limsup. No
uniformity in the list index or vanishing of the signed mass is assumed. -/
theorem r21_middle_190 (ha : 0<α) (d : 0<δ) (hB : δ≤B) :
    ∃ β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ), MatchesTime ℓ B β ∧
      (∀ j,Macro188 B (time190 (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j))) ∧
      (∀ j r,0<r → ∀ᶠ n in atTop,
        middle190Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j) n <
          ‖prescribedTest p ℓ α δ B-fixedSum (prescribedLists p ℓ α δ B j)‖*weakCost p ℓ B+r) ∧
      Tendsto (fun j => limsup
        (middle190Error (m:=m) p a g α δ B β (prescribedLists p ℓ α δ B j)) atTop)
        atTop (𝓝 0) := by
  obtain ⟨β,inv,tracks⟩ := fixed_frequency_choice p a scale hl hd aspect g hg (d.le.trans hB)
  have v (j) := step190 p a scale hd aspect g hg hl ha d hB β inv tracks
    (prescribedLists p ℓ α δ B j)
  refine ⟨β,inv,fun j => (v j).1,fun j => (v j).2,?_⟩
  refine size_then_test_limit _ _ (fun _ _ => by unfold middle190Error; split <;> positivity)
    ?_ (fun j => (v j).2)
  have t := ((tendsto_const_nhds (x:=prescribedTest p ℓ α δ B)).sub
    (prescribed_lists_tendsto p ℓ α δ B)).norm.mul_const (weakCost p ℓ B)
  simpa only [sub_self,norm_zero,zero_mul] using t

end
end SlabHeat3D.EulerSum
