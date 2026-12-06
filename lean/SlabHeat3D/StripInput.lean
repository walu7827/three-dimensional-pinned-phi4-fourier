import SlabHeat3D.StripFejer
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

private theorem class_sq_integral (f : C(PacketPoint,ℂ)) :
    ‖symbolClass f‖^2=∫ q,‖f (framePoint q)‖^2 ∂frameLaw := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [symbol_class_ae f] with q h
  rw [h,real_inner_self_eq_norm_sq]
  rfl

private theorem strip_input_limit (f : C(PacketPoint,ℂ)) (T : ℕ → ScalarPolynomialData)
    {C : ℝ} (b : ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤C)
    (u : ∀ n x,‖scalarPolynomial (T n).terms x‖≤C)
    (v : ∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 →
      Tendsto (fun n => scalarPolynomial (T n).terms x) atTop (𝓝 (f x))) :
    Tendsto (fun n => polynomialInput (T n)) atTop (𝓝 (symbolClass f)) := by
  let p (n) : C(PacketPoint,ℂ) := ⟨_,scalar_polynomial_cont (T n).terms⟩
  let D (n) (q) := ‖p n (framePoint q)-f (framePoint q)‖^2
  have c : Continuous framePoint := by unfold framePoint; fun_prop
  have m (n) : AEStronglyMeasurable (D n) frameLaw :=
    ((((p n).continuous.sub f.continuous).comp c).norm.pow 2).aestronglyMeasurable
  have a (n) : ∀ᵐ q ∂frameLaw,‖D n q‖≤(C+C)^2 := by
    filter_upwards [frame_interior] with q hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤D n q from sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (u n _) (b _ (Ioo_subset_Icc_self hx.1)))) _
  have l : ∀ᵐ q ∂frameLaw,Tendsto (fun n => D n q) atTop (𝓝 0) := by
    filter_upwards [frame_interior] with q hx
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
      (((v (framePoint q) hx.1).sub_const (f (framePoint q))).norm.pow 2)
  have t := tendsto_integral_of_dominated_convergence _ m (integrable_const _) a
    (f:=fun _ => 0) l
  rw [integral_zero] at t
  have h : Tendsto (fun n => ‖polynomialInput (T n)-symbolClass f‖^2) atTop (𝓝 0) := by
    refine t.congr (fun n => ?_)
    change _=‖symbolClass (p n)-symbolClass f‖^2
    rw [←map_sub,class_sq_integral]
    rfl
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt)

/-- The same input sequence works in the board L² estimate and pointwise
at every interior reflected endpoint after the mirror projection. -/
theorem strip_odd_input (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ (T : ℕ → ScalarPolynomialData) (C : ℝ),0≤C ∧
      Tendsto (fun n => polynomialInput (T n)) atTop (𝓝 (symbolClass f)) ∧
      (∀ n x,‖oddSymbol (scalarPolynomial (T n).terms) x‖≤C) ∧
      (∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 →
        Tendsto (fun n => oddSymbol (scalarPolynomial (T n).terms) x) atTop (𝓝 (f x))) := by
  obtain ⟨T,C,h,b,u,v⟩ := strip_polynomials f
  refine ⟨T,C,h,strip_input_limit f T b u v,?_,?_⟩
  · intro n x
    rw [oddSymbol,norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (norm_sub_le _ _).trans ((add_le_add (u n _) (u n _)).trans_eq (by ring))
  · intro x hx
    have r : (reflectWave x).1 ∈ Ioo (0:ℝ) 1 := by
      change 0<1-x.1 ∧ 1-x.1<1
      constructor <;> linarith [hx.1,hx.2]
    have t := ((v x hx).sub (v _ r)).div_const 2
    rw [hf x (Ioo_subset_Icc_self hx),show (f x- -f x)/2=f x by ring] at t
    exact t

end
end SlabHeat3D
