import SlabHeat3D.Transfer44Product
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "vol" => fun n => slabVolume n (m n)

/-- For the last factor of (96), keep the polarization of every
approximant. The true matrix can also contain boundary errors. -/
def exchanges44 (A : ∀ n,Sqₙ n) (K : ℝ) : Prop :=
  0≤K ∧ ∀ d : ℝ,0<d → ∃ (ι : Type) (_ : Fintype ι) (P : ι → SlabMode),
    swaps44 P ∧ ∀ᶠ n in atTop,RowHSApprox (vol n) (A n) (board44 P) K d

variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

/-- Removing the approximations in (96). Intersect the good sets of
times only over a countable sequence of tolerances. -/
theorem transfer44_limit (hm : Tendsto m atTop atTop) {L R F : ∀ n,Sqₙ n} {l r b : ℝ}
    (x : translates44 L l) (y : translates44 R r) (z : exchanges44 F b) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
      Tendsto (fun n => rms44 (pairBoard44 (W n) (n*t) (L n) (R n) (F n))) atTop (𝓝 0) := by
  let C := r*(b+l)+l*b
  let f := fun t n => rms44 (pairBoard44 (W n) (n*t) (L n) (R n) (F n))
  have lp := x.1
  have rp := y.1
  have bp := z.1
  have cp : 0<C+1 := by unfold C; positivity
  have small (e : ℝ) (he : 0<e) :
      ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),∀ᶠ n in atTop,f t n<e := by
    let d := (e/2)/(C+1)
    have hd : 0<d := div_pos (half_pos he) cp
    obtain ⟨_,_,P,u⟩ := x.2 d hd
    obtain ⟨_,_,Q,v⟩ := y.2 d hd
    obtain ⟨_,_,G,g,w⟩ := z.2 d hd
    filter_upwards [opposite44_limit P Q G p a s scale hm g T,ae_restrict_mem measurableSet_Ioc]
      with t h ht
    have m₀ := (h.const_mul (l*b*r)).sqrt
    rw [mul_zero,Real.sqrt_zero] at m₀
    filter_upwards [u,v,w,m₀.eventually_lt_const (half_pos he)] with n i j k endpt
    have q := transfer44_product p (a n) (s n) i j k (mul_nonneg (Nat.cast_nonneg n) ht.1.le)
    have h₁ : C*d≤e/2 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ _ cp.ne')
    have h₂ := (rms44_square q.pos q.second).trans_lt endpt
    exact (rms44_compare _ _).trans_lt
      ((add_lt_add_of_le_of_lt (q.gap.trans h₁) h₂).trans_eq (add_halves e))
  have h := ae_all_iff.mpr (fun j : ℕ => small (1/((j:ℝ)+1)) (by positivity))
  filter_upwards [h] with t good
  refine tendsto_order.mpr ⟨fun d hd => Eventually.of_forall fun _ =>
    hd.trans_le (rms44_nonneg _),fun d hd => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hd
  exact (good j).mono fun _ h => h.trans hj

end
end SlabHeat3D.EulerSum
