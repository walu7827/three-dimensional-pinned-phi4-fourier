import SlabHeat3D.Mixed44Exchange
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

theorem mixed44_cont (W : Root) (X Y F : Mat) :
    Continuous (fun t => rms44 (pairBoard44 W t X Y F)) := by
  have e (i j : J) : Continuous (fun t => evolutionMatrix W t i j) :=
    Complex.continuous_ofReal.comp (coefficient_cont W j i)
  apply Continuous.mul continuous_const
  apply reading_length_cont
  intro i
  simp only [pairBoard44,Matrix.mul_apply,Matrix.transpose_apply]
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_finset_sum _ fun _ _ =>
      (continuous_finset_sum _ fun _ _ => continuous_const.mul (e _ _)).mul continuous_const).mul
      (continuous_finset_sum _ fun _ _ => continuous_const.mul (e _ _))

def mixedAverage44 (W : Root) (ν ε B : ℝ) (Y : Mat) :=
  ∫ t in Ioc (0:ℝ) B,rms44 (pairBoard44 W (n*t) (complexChart W⁻¹) Y (energyPair44 W ν ε))

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

/-- (94) applied to the differentiated inner pair, then dominated in
macroscopic time. A single coarse approximation supplies the bound. -/
theorem mixed44_average (hl : 0<ℓ) (hm : Tendsto m atTop atTop) {Y : ∀ n,Sqₙ n}
    {K : ℝ} (y : translates44 Y K) (B : ℝ) :
    Tendsto (fun n => mixedAverage44 (W n) ν (ε n) B (Y n)) atTop (𝓝 0) := by
  have x := transfer44_inverse (m:=m) p a s scale
  obtain ⟨b,f⟩ := mixed44_exchange p a s scale hl hm
  have lim := transfer44_limit p a s scale hm x y f B
  let Z := fun n (t : ℝ) => pairBoard44 (W n) (n*t) (complexChart (W n)⁻¹) (Y n)
    (energyPair44 (W n) ν (ε n))
  let d := (inverseBound44 ν+2)*b*K
  have kd : 0≤d := mul_nonneg (mul_nonneg x.1 f.1) y.1
  obtain ⟨_,_,_,u⟩ := x.2 1 zero_lt_one
  obtain ⟨_,_,_,v⟩ := y.2 1 zero_lt_one
  obtain ⟨_,_,_,_,w⟩ := f.2 1 zero_lt_one
  have bound : ∀ᶠ n in atTop,∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),‖rms44 (Z n t)‖≤d := by
    filter_upwards [u,v,w] with n a₁ a₂ a₃
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have g := (transfer44_product p (a n) (s n) a₁ a₂ a₃
      (mul_nonneg (Nat.cast_nonneg n) ht.1.le)).first
    rw [Real.norm_of_nonneg (rms44_nonneg _)]
    exact site44_sup kd (fun _ => (row_frame_pair g).entry _ _)
  have c (n) : Continuous (fun t => rms44 (Z n t)) :=
    (mixed44_cont _ _ _ _).comp (continuous_const.mul continuous_id)
  have r := tendsto_integral_filter_of_dominated_convergence
    (F:=fun n t => rms44 (Z n t)) (f:=fun _ => (0:ℝ)) (fun _ => d)
    (Eventually.of_forall fun n => (c n).aestronglyMeasurable) bound (integrable_const _) lim
  rw [integral_zero] at r
  exact r

end
end SlabHeat3D.EulerSum
