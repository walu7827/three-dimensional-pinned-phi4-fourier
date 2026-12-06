import SlabHeat3D.MeanStatement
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
variable {B : ℝ}

include scale in
theorem result151 (hl : 0<ℓ) (hm : Tendsto m atTop atTop) (hb : 0≤B)
    (F : ∀ n,ℝ → Rootₙ n → ℝ → Sqₙ n)
    (input : ∀ (x : ℕ → ℝ) (b : ∀ n,0≤x n) (s : ∀ n,3*x n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) →
      let V := fun n => hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)
      Reads151 V ν x B (fun n => F n (x n) (V n))) :
    Result151 p a B F := by
  have u := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at u
  have small := u.eventually_lt_const (pow_pos p 4)
  let x := fun n => if 3*ε n<ν^4 then ε n else 0
  have b (n) : 0≤x n := by unfold x; split; exact a n; exact le_rfl
  have s (n) : 3*x n<ν^4 := by unfold x; split; assumption; rw [mul_zero]; positivity
  have q : Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [x,h])
  let V := fun n => hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)
  let K := fun n => physicalHartree n (m n) p zero_le_one (b n) (s n)
  let A := fun n => F n (x n) (V n)
  let r := fun n => rate151 (V n) (K n) (gap149 (V n) ν (x n)) (x n)
  have t : Reads151 V ν x B A := input x b s q
  obtain ⟨d,k,h⟩ := t.1
  have same (n) (e : 3*ε n<ν^4) : x n=ε n := if_pos e
  unfold Result151
  intro mean size
  have eqsize (n) (e : 3*ε n<ν^4) (η v w y z L) :
      size n η v w y z L=size44 (main151 (V n) (K n) (gap149 (V n) ν (x n)) (x n)
        (A n η) v w y z L (B*n) (η/n)) :=
    (board151_eq p (b n) (a n) (s n) (same n e)
      (fun f U H => size44 (main151 U H (gap149 U ν f) f
        (F n f U η) v w y z L (B*n) (η/n)))).symm
  refine ⟨?_,?_,?_⟩
  · intro η
    have g : ∀ᵐ t₀ ∂volume.restrict (Ioc (0:ℝ) B),∀ v w,v<w →
        Tendsto (fun n => siteRMS44 (r n (A n η) v w (n*t₀))) atTop (𝓝 0) :=
      ae_all_iff.mpr fun v => ae_all_iff.mpr fun w => by
        by_cases l : v<w
        · exact (rms151_limit p b s q hl hm t η l).mono fun _ z _ => z
        · exact Eventually.of_forall fun _ z => (l z).elim
    filter_upwards [g.filter_mono (ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl))]
      with t₀ z
    intro v w l
    have lim := (z v w l).pow 2
    rw [zero_pow (by decide : 2≠0)] at lim
    apply lim.congr'
    filter_upwards [small] with n e
    rw [square151]
    exact board151_eq p (b n) (a n) (s n) (same n e)
      (fun f U H => (∑ i,‖rate151 U H (gap149 U ν f) f (F n f U η) v w (n*t₀) i‖^2)/
        slabVolume n (m n))
  · have j : 0≤major151 ν d := abs_nonneg _
    refine ⟨longRows44 ν d^2*(B*major151 ν d),by positivity,?_⟩
    filter_upwards [small,positive151 b q hl,h] with n e g h
    intro η v w y z L l
    rw [eqsize n e,←same n e,mul_comm _ (x n*n)]
    exact (main151_size p (b n) (s n) g k (h η) hb l (η/n) v w y z).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (time151_bound p (b n) (s n) g k (h η) hb v w) (sq_nonneg _)) (by positivity))
  intro η v w lt y z L l
  have lim := (time151_limit p b s q hl hm t η lt).const_mul (longRows44 ν d^2)
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [small] with n e
    rw [eqsize n e]
    exact div_nonneg (size44_nonneg _) (mul_nonneg (a n) (Nat.cast_nonneg _))
  filter_upwards [small,positive151 b q hl,h,eventually_gt_atTop (0:ℕ)] with n e g h hn
  rw [eqsize n e,←same n e,div_le_iff₀ (by positivity : 0<x n*n),mul_comm _ (x n*n)]
  exact main151_size p (b n) (s n) g k (h η) hb (l n) (η/n) v w y z

end
end SlabHeat3D.EulerSum
