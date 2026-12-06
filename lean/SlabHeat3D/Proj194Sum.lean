import SlabHeat3D.Proj194Harmonic
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

include scale hd aspect hg in
/-- One integrable majorant for all lower rows, both on the layer
and after the harmonic action needed on the left of (175). -/
theorem sum_lower194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ t : ℝ,0<t → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let μ := gibbs n (m n) ν 1 (ε n)
        let K := K₀ n s β l η j
        ∀ Y,Y=K ∨ Y=harmonicAction V K →
          (∑ k : Fin (layerPred j+3),
            layerSize (act194 (energyAppellGram V μ (k:=k.val)) Y))≤ε n*(t*b η) := by
  let m' := layerPred j+3
  choose b ib bp hw using fun k : Fin m' =>
    lower194 p a scale hd aspect g hg ha d hB β l j k.val k.isLt
  have ip : Integrable (fun η => ∑ k,b k η) :=
    integrable_finset_sum univ (fun k _ => ib k)
  refine ⟨fun η => (m':ℝ)*∑ k,b k η,ip.const_mul _,fun η =>
    mul_nonneg (by positivity) (sum_nonneg fun k _ => bp k η),?_⟩
  intro t ht
  filter_upwards [eventually_all.mpr (fun k => hw k t ht)] with n q
  let h : Fin m' := ⟨0,by unfold m';omega⟩
  obtain ⟨s,_⟩ := q h
  refine ⟨s,fun η => ?_⟩
  dsimp only
  intro Y hy
  calc
    _ ≤ ∑ k : Fin m',(m':ℝ)*(ε n*(t*b k η)) := by
      apply sum_le_sum
      intro k _
      obtain ⟨_,u⟩ := q k
      rcases hy with rfl|rfl
      · have one : (1:ℝ)≤m' := by exact_mod_cast (show 1≤m' by unfold m';omega)
        exact (u η h).1.trans (le_mul_of_one_le_left
          (mul_nonneg (a n) (mul_nonneg ht.le (bp k η))) one)
      · refine (harmonic_column194 p (a n) s _ _).trans
          ((sum_le_sum (fun i _ => (u η i).2)).trans_eq ?_)
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = _ := by rw [←mul_sum,←mul_sum,←mul_sum]; ring

end
end SlabHeat3D.EulerSum
