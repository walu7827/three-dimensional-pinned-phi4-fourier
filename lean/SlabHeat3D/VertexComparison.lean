import SlabHeat3D.PhysicalVertex
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "μ" => staticLaw ν g ε (hartreeProfile n M hν hg he hs)
local notation "G" => gibbs n M ν g ε
local notation "H" => referenceGibbs U

variable {K : Type*} [Fintype K] [DecidableEq K] (b : Option K → Bool)
  {w : Site n M → ℂ} {D : ℝ} (d : ∀ p,‖w p‖≤D)

include d in
theorem physical_vertex_bound {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    WeightBound (physicalVertex (μ t) b w) (D*vertexCost ν g (Fintype.card K)) := by
  have dp := (norm_nonneg _).trans (d 0)
  by_cases k : Fintype.card K=0
  · letI : IsEmpty K := Fintype.card_eq_zero_iff.mp k
    unfold physicalVertex
    simp only [k,if_true]
    exact (empty_weight (K:=K) w d).mono (le_mul_of_one_le_right dp (le_max_left _ _))
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero k)
    have q := cumulant_offset_bound hν hg he hs (show (0:ℝ)≤4 by norm_num)
      univ none (someLeg K) (mem_univ _) (other_legs K)
      (occurrence (n:=n) (M:=M)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (coordinate b) (coordinate_test b) (mem_univ (some i)) (by simp) ht
    rw [card_univ,Fintype.card_option] at q
    unfold physicalVertex
    simp only [k,if_false]
    exact (q.weight d).mono (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) dp)

include d in
theorem physical_vertex_difference :
    WeightBound (physicalVertex G b w-physicalVertex H b w)
      (ε*(D*vertexCost ν g (Fintype.card K))) := by
  have dp := (norm_nonneg _).trans (d 0)
  by_cases k : Fintype.card K=0
  · letI : IsEmpty K := Fintype.card_eq_zero_iff.mp k
    have z := empty_weight (K:=K) (fun _ : S => (0:ℂ))
      (D:=ε*(D*vertexCost ν g (Fintype.card K))) (fun _ => by
        rw [norm_zero]
        exact mul_nonneg he (mul_nonneg dp (zero_le_one.trans (le_max_left _ _))))
    have e : physicalVertex G b w-physicalVertex H b w=(fun _ _ => 0) := by
      funext p y
      simp [physicalVertex]
    rwa [e]
  · have q := cumulant_offset_difference hν hg he hs (show (0:ℝ)≤4 by norm_num)
      univ none (someLeg K) (mem_univ _) (other_legs K)
      (occurrence (n:=n) (M:=M)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (coordinate b) (coordinate_test b)
    rw [card_univ,Fintype.card_option] at q
    have e : physicalVertex G b w-physicalVertex H b w=
        fun p z => w p*((jointCumulant G (coordinate b p z) univ-
          jointCumulant H (coordinate b p z) univ : ℝ):ℂ) := by
      funext p z
      simp [physicalVertex,k,mul_sub]
    rw [e,mul_left_comm ε D]
    exact (q.weight d).mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (le_max_right _ _)) he) dp)

end
end EulerSum
end SlabHeat3D
