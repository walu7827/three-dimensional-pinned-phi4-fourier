import SlabHeat3D.Parts152Scale
import SlabHeat3D.Parts152Odd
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

def Small152 (B : ℝ) (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n) : Prop :=
  ∀ (η : ℝ) (v w : Fin 4),v<w → ∀ (y z : Fin 4) (L : ℕ → ℝ),
    (∀ n,0≤L n) → (∀ᶠ n in atTop,L n≤B*n) →
    Tendsto (fun n =>
      (if s : 3*ε n<ν^4 then
        let V := W n s
        size44 (generator152 V (odd152 (q152 V (Kₙ n s) (gap149 V ν (ε n)) (ε n)
          (F n (ε n) V η) v w y z (L n) (B*n) (η/n))))
      else 0)/(ε n*n)) atTop (𝓝 0)

include scale in
theorem small152_of_mean (hl : 0<ℓ) (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n)
    (h : Result151 p a B F)
    (b : ∃ d : ℝ,0≤d ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,
      PairBound (F n (ε n) (W n s) η) d) :
    Small152 p a B F := by
  obtain ⟨d,k,r⟩ := b
  intro η v w lt y z L l u
  have t := (h.2.2 η v w lt y z L l).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul
      (Real.sqrt 2*((|η| *B+2)*cost152 ν d)))
  rw [mul_zero,add_zero] at t
  have x := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at x
  have g := x.eventually_lt_const (pow_pos p 4)
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards [g] with n s
    rw [dif_pos s]
    exact div_nonneg (size44_nonneg _) (mul_nonneg (a n) (Nat.cast_nonneg _))
  filter_upwards [g,r,u,positive151 a scale hl,eventually_gt_atTop (0:ℕ)] with n s h e hp hn
  dsimp only
  rw [dif_pos s,dif_pos s]
  rw [odd152_generator]
  refine (div_le_div_of_nonneg_right (odd152_size _) (mul_nonneg (a n) (Nat.cast_nonneg _))).trans ?_
  exact generator152_scale p (a n) s hp hn k (h s η) (l n) e v w y z η

include scale in
theorem small152 (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (hb : 0≤B)
    (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n)
    (input : ∀ (x : ℕ → ℝ) (b : ∀ n,0≤x n) (s : ∀ n,3*x n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) →
      let V := fun n => hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)
      Reads151 V ν x B (fun n => F n (x n) (V n))) :
    Small152 p a B F := by
  apply small152_of_mean p a scale hl F (result151 p a scale hl hm hb F input)
  let x := fun n => if 3*ε n<ν^4 then ε n else 0
  have b (n) : 0≤x n := by unfold x; split; exact a n; exact le_rfl
  have s (n) : 3*x n<ν^4 := by unfold x; split; assumption; rw [mul_zero]; positivity
  have u := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at u
  have q : Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) :=
    scale.congr' ((u.eventually_lt_const (pow_pos p 4)).mono fun n h => by simp [x,h])
  obtain ⟨d,k,r⟩ := (input x b s q).1
  refine ⟨d,k,r.mono fun n h t η => ?_⟩
  have e (f : ℝ) (j : 0≤f) (g : 3*f<ν^4) (eq : f=ε n)
      (z : PairBound (F n f (hartreeEnergyRoot n (m n) p zero_le_one j g) η) d) :
      PairBound (F n (ε n) (W n t) η) d := by subst f; exact z
  exact e (x n) (b n) (s n) (if_pos t) (h η)

end
end SlabHeat3D.EulerSum
