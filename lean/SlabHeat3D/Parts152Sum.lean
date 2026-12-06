import SlabHeat3D.Parts152Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "Rootₙ" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "Kₙ" => fun n (s : 3*ε n<ν^4) => physicalHartree n (m n) p zero_le_one (a n) s
variable {B : ℝ}

theorem sum152_size {n M : ℕ} [NeZero M] (s : Finset (Fin 4 × Fin 3))
    (f : Fin 4 × Fin 3 → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ) :
    size44 (∑ j ∈ s,f j)≤∑ j ∈ s,size44 (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [size44,rowHS,cLength,cMass]
  | @insert j s e ih =>
    rw [sum_insert e,sum_insert e]
    exact (size152_add _ _).trans (add_le_add le_rfl ih)

def Result152 (B : ℝ) (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n) : Prop :=
  ∀ (η : ℝ) (L : ℕ → ℝ), (∀ n,0≤L n) → (∀ᶠ n in atTop,L n≤B*n) →
    Tendsto (fun n =>
      (if s : 3*ε n<ν^4 then
        let V := W n s
        let Q := collect152 fun v w y z =>
          q152 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
            (F n (ε n) V η) v w y z (L n) (B*n) (η/n)
        size44 (generator152 V (odd152 Q))
      else 0)/(ε n*n)) atTop (𝓝 0)

theorem result152 (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n)
    (h : Small152 p a B F) : Result152 p a B F := by
  intro η L l u
  let G := fun n (s : 3*ε n<ν^4) (j : Fin 4 × Fin 3) =>
    generator152 (W n s) (odd152 (q152 (W n s) (Kₙ n s) (gap149 (W n s) ν (ε n)) (ε n)
      (F n (ε n) (W n s) η) j.1 (pairedTail j.1 j.2)
        (pairedTail j.1 (pairedTail j.2 0)) (pairedTail j.1 (pairedTail j.2 1))
        (L n) (B*n) (η/n)))
  let f := fun (j : Fin 4 × Fin 3) n =>
    (if s : 3*ε n<ν^4 then size44 (G n s j) else 0)/(ε n*n)
  have t (j) (hj : j ∈ labels152) : Tendsto (f j) atTop (𝓝 0) :=
    h η _ _ (mem_filter.mp hj).2 _ _ L l u
  have q := tendsto_finset_sum labels152 t
  simp only [sum_const_zero] at q
  refine squeeze_zero (fun n => div_nonneg ?_ (mul_nonneg (a n) (Nat.cast_nonneg _))) ?_ q
  · split
    · exact size44_nonneg _
    · exact le_rfl
  intro n
  by_cases s : 3*ε n<ν^4
  · simp only [f,dif_pos s,odd152_collect,generator152_collect,←sum_div]
    exact div_le_div_of_nonneg_right (sum152_size labels152 (G n s)) (mul_nonneg (a n) (Nat.cast_nonneg _))
  simp [f,s]

end
end SlabHeat3D.EulerSum
