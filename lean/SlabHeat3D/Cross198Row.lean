import SlabHeat3D.Cross198Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "X" => ComplexSlots J 6

theorem picked_row198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a)
    (s : Pick198 1) (t : Pick198 3) (a : Fin 4 → J) :
    (∑ d,(entry198 p hg he hs a d s.val t.val:ℂ)*K d)=
      (-6:ℂ)*6*send197 U false (triple197 U (Equiv.refl _) K) (slotPerm (out198 s) a) := by
  rw [sum_fill198 t,send_pack198,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [entry_fill198,filled198 K hk,Complex.ofReal_mul]
  let b := ((-6:ℝ):ℂ)*((∑ i : I,energyPositionRow U⁻¹ i (a (layout198 s (.inl 0)))*
    ∏ r,energyPositionRow U⁻¹ i (u r):ℝ):ℂ)
  rw [show (∑ d,(energyAppellGram U ρ (a ∘ remain198 s) d:ℂ)*b*K (pack198 u d))=
      b*∑ d,(energyAppellGram U ρ (a ∘ remain198 s) d:ℂ)*K (pack198 u d) by
        rw [mul_sum]; exact sum_congr rfl fun d _ => by ring]
  rw [harmonic_pack198 p hg he hs K hk]
  unfold b
  push_cast
  ring

theorem selected_sum198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a) (a : Fin 4 → J) :
    (∑ d,((∑ s ∈ powersetCard 1 univ,∑ t ∈ powersetCard 3 univ,
      entry198 p hg he hs a d s t:ℝ):ℂ)*K d)=
      ∑ s : Pick198 1,∑ _t : Pick198 3,(-6:ℂ)*6*
        send197 U false (triple197 U (Equiv.refl _) K) (slotPerm (out198 s) a) := by
  have sub {r : ℕ} (f : Finset (Fin (r+3)) → ℝ) :
      (∑ t ∈ powersetCard r univ,f t)=∑ t : Pick198 r,f t.val :=
    (sum_attach _ _).symm
  simp_rw [sub (r:=1),sub (r:=3),Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => picked_row198 p hg he hs K hk s t a

end
end SlabHeat3D.EulerSum
