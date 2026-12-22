import SlabHeat3D.KernelOp
import SlabHeat3D.GridCells

/-! # M3, Lemma le:return-positive: grid sums against step functions

Paper (proof of Lemma le:return-positive): "the normalizations of the two
ascents give probability weights for both the kernel and the free sum.
Hence the cross part is a Riemann sum of a continuous kernel."

A grid function `g` on the cells of the wave torus is the step function
`g(cell(w))`. Against step functions a continuous multiplication or a
continuous kernel differs from its sampled grid sum by at most the
oscillation over a cell times the grid norms.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

local notation "H" => Lp ℂ 2 waveLaw
local notation "KS" => C(SlabWave × SlabWave,ℂ)

variable {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
local notation "Cell" => CellGrid N₁ N₂ N₃
local notation "cell" => cellIdx3 N₁ N₂ N₃
local notation "G" => ((N₁*N₂*N₃:ℕ):ℝ)

/-- The step function of a grid function. -/
def stepFun (g : Cell → ℂ) (w : SlabWave) : ℂ := g (cell w)

theorem stepFun_meas (g : Cell → ℂ) : StronglyMeasurable (stepFun g) :=
  (StronglyMeasurable.of_discrete (f:=g)).comp_measurable (cellIdx3_measurable _ _ _)

theorem stepFun_bound (g : Cell → ℂ) (w : SlabWave) : ‖stepFun g w‖ ≤ ∑ j,‖g j‖ :=
  Finset.single_le_sum (f:=fun j => ‖g j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ _)

theorem stepFun_memLp (g : Cell → ℂ) : MemLp (stepFun g) 2 waveLaw :=
  MemLp.of_bound (stepFun_meas g).aestronglyMeasurable _ (Eventually.of_forall (stepFun_bound g))

/-- The step function in `L²`. -/
def cellLp (g : Cell → ℂ) : H := (stepFun_memLp g).toLp _

theorem cellLp_ae (g : Cell → ℂ) : (cellLp g : SlabWave → ℂ) =ᵐ[waveLaw] stepFun g :=
  (stepFun_memLp g).coeFn_toLp

theorem G_pos : (0:ℝ)<G := by
  have : 0<N₁*N₂*N₃ := Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) (NeZero.pos _)
  exact_mod_cast this

/-- Integrals of cell functions are grid averages. -/
theorem integral_step (g : Cell → ℂ) : ∫ w,g (cell w) ∂waveLaw=(G:ℂ)⁻¹*∑ j,g j := by
  rw [integral_cellIdx3 g,Complex.real_smul]; push_cast; rfl

theorem integral_step_real (g : Cell → ℝ) : ∫ w,g (cell w) ∂waveLaw=G⁻¹*∑ j,g j := by
  rw [integral_cellIdx3 g,smul_eq_mul]

theorem cellLp_inner (g f : Cell → ℂ) : ⟪cellLp g,cellLp f⟫_ℂ=(G:ℂ)⁻¹*∑ j,conj (g j)*f j := by
  rw [inner_L2_form,← integral_step]
  refine integral_congr_ae ?_
  filter_upwards [cellLp_ae g,cellLp_ae f] with w e1 e2
  rw [e1,e2]; rfl

theorem cellLp_norm_sq (g : Cell → ℂ) : ‖cellLp g‖^2=G⁻¹*∑ j,‖g j‖^2 := by
  have e := cellLp_inner g g
  rw [inner_self_eq_norm_sq_to_K] at e
  have e2 : ∀ j,conj (g j)*g j=((‖g j‖^2:ℝ):ℂ) := fun j => by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [e2] at e
  have : ((‖cellLp g‖^2:ℝ):ℂ)=((G⁻¹*∑ j,‖g j‖^2:ℝ):ℂ) := by push_cast at e ⊢; exact e
  exact_mod_cast this

/-- Cauchy–Schwarz for grid averages. -/
theorem grid_cs (a b : Cell → ℝ) (ha : ∀ j,0 ≤ a j) (hb : ∀ j,0 ≤ b j) :
    G⁻¹*∑ j,a j*b j ≤ Real.sqrt (G⁻¹*∑ j,a j^2)*Real.sqrt (G⁻¹*∑ j,b j^2) := by
  have g0 := G_pos (N₁:=N₁) (N₂:=N₂) (N₃:=N₃)
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have cs2 : (∑ j,a j*b j)^2 ≤ (∑ j,a j^2)*(∑ j,b j^2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    exact this
  calc (G⁻¹*∑ j,a j*b j)^2=G⁻¹^2*(∑ j,a j*b j)^2 := by ring
    _ ≤ G⁻¹^2*((∑ j,a j^2)*(∑ j,b j^2)) := mul_le_mul_of_nonneg_left cs2 (by positivity)
    _ = _ := by ring

theorem grid_l1_le (g : Cell → ℂ) : G⁻¹*∑ j,‖g j‖ ≤ ‖cellLp g‖ := by
  have := grid_cs (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => ‖g j‖) (fun _ => 1) (fun _ => norm_nonneg _)
    (fun _ => zero_le_one)
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ] at this
  have c : (Fintype.card Cell:ℝ)=G := by simp [CellGrid,Fintype.card_prod,ZMod.card]; ring
  rw [nsmul_eq_mul,mul_one,c,inv_mul_cancel₀ G_pos.ne',Real.sqrt_one,mul_one] at this
  rw [← Real.sqrt_sq (norm_nonneg (cellLp g)),cellLp_norm_sq]
  exact this

theorem grid_l1l1_le (g f : Cell → ℂ) : G⁻¹*∑ j,‖g j‖*‖f j‖ ≤ ‖cellLp g‖*‖cellLp f‖ := by
  have := grid_cs (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => ‖g j‖) (fun j => ‖f j‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg (cellLp g)),← Real.sqrt_sq (norm_nonneg (cellLp f)),cellLp_norm_sq,
    cellLp_norm_sq]
  exact this

theorem bdd_integrable {F : SlabWave → ℂ} (hF : AEStronglyMeasurable F waveLaw) {C : ℝ} (h : ∀ x,‖F x‖ ≤ C) :
    Integrable F waveLaw :=
  Integrable.of_bound hF C (Eventually.of_forall h)

theorem cont_bound {m : SlabWave → ℂ} (hm : Continuous m) : ∃ C,∀ x,‖m x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  exact ⟨C,fun x => hC x (mem_univ x)⟩

theorem step_aesm (g : Cell → ℂ) : AEStronglyMeasurable (fun x => g (cell x)) waveLaw :=
  (stepFun_meas g).aestronglyMeasurable

/-- **Riemann sum of a multiplication against step functions.** -/
theorem mul_riemann {m : SlabWave → ℂ} (hm : Continuous m) {ε : ℝ}
    (hε : ∀ w,‖m w-m (cellPoint3 (cell w))‖ ≤ ε) (g f : Cell → ℂ) :
    ‖⟪cellLp g,waveMul hm (cellLp f)⟫_ℂ-(G:ℂ)⁻¹*∑ j,conj (g j)*(m (cellPoint3 j)*f j)‖ ≤
      ε*(‖cellLp g‖*‖cellLp f‖) := by
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  obtain ⟨Cm,hCm⟩ := cont_bound hm
  rw [waveMul_L2_form,← integral_step (fun j => conj (g j)*(m (cellPoint3 j)*f j))]
  have e : ∫ x,conj (cellLp g x)*(m x*cellLp f x) ∂waveLaw=∫ x,conj (g (cell x))*(m x*f (cell x)) ∂waveLaw := by
    refine integral_congr_ae ?_
    filter_upwards [cellLp_ae g,cellLp_ae f] with x e1 e2
    rw [e1,e2]; rfl
  have i1 : Integrable (fun x => conj (g (cell x))*(m x*f (cell x))) waveLaw :=
    bdd_integrable ((step_aesm (fun j => conj (g j))).mul (hm.aestronglyMeasurable.mul (step_aesm f)))
      (C:=(∑ j,‖g j‖)*(Cm*∑ j,‖f j‖)) fun x => by
        rw [norm_mul,norm_mul,Complex.norm_conj]
        exact mul_le_mul (stepFun_bound g x) (mul_le_mul (hCm x) (stepFun_bound f x) (norm_nonneg _)
          ((norm_nonneg _).trans (hCm x))) (by positivity) (by positivity)
  have i2 : Integrable (fun x => conj (g (cell x))*(m (cellPoint3 (cell x))*f (cell x))) waveLaw :=
    cell_integrable (cellIdx3_measurable _ _ _) (fun j => conj (g j)*(m (cellPoint3 j)*f j))
  rw [e,← integral_sub i1 i2]
  calc ‖∫ x,conj (g (cell x))*(m x*f (cell x))-conj (g (cell x))*(m (cellPoint3 (cell x))*f (cell x)) ∂waveLaw‖
        ≤ ∫ x,ε*(‖g (cell x)‖*‖f (cell x)‖) ∂waveLaw := by
          refine norm_integral_le_of_norm_le ((cell_integrable (cellIdx3_measurable _ _ _)
            (fun j => ‖g j‖*‖f j‖)).const_mul ε) (Eventually.of_forall fun x => ?_)
          rw [← mul_sub,← sub_mul,norm_mul,norm_mul,Complex.norm_conj]
          calc ‖g (cell x)‖*(‖m x-m (cellPoint3 (cell x))‖*‖f (cell x)‖)
              ≤ ‖g (cell x)‖*(ε*‖f (cell x)‖) := by gcongr; exact hε x
            _ = _ := by ring
    _ = ε*(G⁻¹*∑ j,‖g j‖*‖f j‖) := by
          rw [integral_const_mul,integral_step_real (fun j => ‖g j‖*‖f j‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (grid_l1l1_le g f) ε0

theorem kernelFun_cellLp (k : KS) (f : Cell → ℂ) (x : SlabWave) :
    kernelFun k (cellLp f) x=∫ y,k (x,y)*f (cell y) ∂waveLaw := by
  unfold kernelFun
  refine integral_congr_ae ?_
  filter_upwards [cellLp_ae f] with y e
  rw [e]; rfl

/-- **Riemann sum of a continuous kernel against step functions.** -/
theorem kernel_riemann (k : KS) {ε : ℝ}
    (hε : ∀ x y,‖k (x,y)-k (cellPoint3 (cell x),cellPoint3 (cell y))‖ ≤ ε) (g f : Cell → ℂ) :
    ‖⟪cellLp g,kOp k (cellLp f)⟫_ℂ-
      (G:ℂ)⁻¹*∑ j,conj (g j)*((G:ℂ)⁻¹*∑ j',k (cellPoint3 j,cellPoint3 j')*f j')‖ ≤
      ε*(‖cellLp g‖*‖cellLp f‖) := by
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 0)
  have g0 := G_pos (N₁:=N₁) (N₂:=N₂) (N₃:=N₃)
  set Af : ℝ := G⁻¹*∑ j,‖f j‖
  have Af0 : 0 ≤ Af := by positivity
  -- the two inner integrals and their difference
  have ik (x : SlabWave) : Integrable (fun y => k (x,y)*f (cell y)) waveLaw :=
    bdd_integrable ((k.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
      (step_aesm f)) (C:=‖k‖*∑ j,‖f j‖) fun y => by
        rw [norm_mul]; exact mul_le_mul (k.norm_coe_le_norm _) (stepFun_bound f y) (norm_nonneg _) (norm_nonneg _)
  have ig (x : SlabWave) : Integrable (fun y => k (cellPoint3 (cell x),cellPoint3 (cell y))*f (cell y)) waveLaw :=
    cell_integrable (cellIdx3_measurable _ _ _) (fun j' => k (cellPoint3 (cell x),cellPoint3 j')*f j')
  set D : SlabWave → ℂ := fun x => ∫ y,(k (x,y)-k (cellPoint3 (cell x),cellPoint3 (cell y)))*f (cell y) ∂waveLaw
  have hD (x : SlabWave) : ‖D x‖ ≤ ε*Af := by
    calc ‖D x‖ ≤ ∫ y,ε*‖f (cell y)‖ ∂waveLaw := by
          refine norm_integral_le_of_norm_le ((cell_integrable (cellIdx3_measurable _ _ _)
            (fun j => ‖f j‖)).const_mul ε) (Eventually.of_forall fun y => ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hε x y) (norm_nonneg _)
      _ = ε*Af := by rw [integral_const_mul,integral_step_real (fun j => ‖f j‖)]
  have eD (x : SlabWave) : kernelFun k (cellLp f) x=
      (G:ℂ)⁻¹*∑ j',k (cellPoint3 (cell x),cellPoint3 j')*f j'+D x := by
    rw [kernelFun_cellLp,← integral_step (fun j' => k (cellPoint3 (cell x),cellPoint3 j')*f j')]
    simp only [D]
    have := integral_add (ig x) ((ik x).sub (ig x))
    simp only [Pi.sub_apply] at this
    rw [show (∫ y,k (x,y)*f (cell y) ∂waveLaw)=∫ y,k (cellPoint3 (cell x),cellPoint3 (cell y))*f (cell y)+
      (k (x,y)*f (cell y)-k (cellPoint3 (cell x),cellPoint3 (cell y))*f (cell y)) ∂waveLaw from
        integral_congr_ae (Eventually.of_forall fun y => by simp only; ring),this]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  have kc : Continuous (kernelFun k (cellLp f)) := kernelFun_cont k (cellLp f)
  have Dm : AEStronglyMeasurable D waveLaw := by
    have : D=fun x => kernelFun k (cellLp f) x-(G:ℂ)⁻¹*∑ j',k (cellPoint3 (cell x),cellPoint3 j')*f j' := by
      funext x; rw [eD]; ring
    rw [this]
    exact kc.aestronglyMeasurable.sub (step_aesm (fun j => (G:ℂ)⁻¹*∑ j',k (cellPoint3 j,cellPoint3 j')*f j'))
  rw [kOp_L2_form]
  have e : ∫ x,conj (cellLp g x)*kernelFun k (cellLp f) x ∂waveLaw=
      ∫ x,conj (g (cell x))*((G:ℂ)⁻¹*∑ j',k (cellPoint3 (cell x),cellPoint3 j')*f j')+
        conj (g (cell x))*D x ∂waveLaw := by
    refine integral_congr_ae ?_
    filter_upwards [cellLp_ae g] with x e1
    rw [e1,eD]; simp only [stepFun]; ring
  have i1 : Integrable (fun x => conj (g (cell x))*((G:ℂ)⁻¹*∑ j',k (cellPoint3 (cell x),cellPoint3 j')*f j'))
      waveLaw :=
    cell_integrable (cellIdx3_measurable _ _ _) (fun j => conj (g j)*((G:ℂ)⁻¹*∑ j',k (cellPoint3 j,cellPoint3 j')*f j'))
  have i2 : Integrable (fun x => conj (g (cell x))*D x) waveLaw :=
    bdd_integrable ((step_aesm (fun j => conj (g j))).mul Dm) (C:=(∑ j,‖g j‖)*(ε*Af)) fun x => by
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul (stepFun_bound g x) (hD x) (norm_nonneg _) (by positivity)
  rw [e,integral_add i1 i2,
    integral_step (fun j => conj (g j)*((G:ℂ)⁻¹*∑ j',k (cellPoint3 j,cellPoint3 j')*f j')),add_sub_cancel_left]
  calc ‖∫ x,conj (g (cell x))*D x ∂waveLaw‖ ≤ ∫ x,‖g (cell x)‖*(ε*Af) ∂waveLaw := by
        refine norm_integral_le_of_norm_le ((cell_integrable (cellIdx3_measurable _ _ _)
          (fun j => ‖g j‖)).mul_const _) (Eventually.of_forall fun x => ?_)
        rw [norm_mul,Complex.norm_conj]; exact mul_le_mul_of_nonneg_left (hD x) (norm_nonneg _)
    _ = ε*((G⁻¹*∑ j,‖g j‖)*Af) := by
        rw [integral_mul_const,integral_step_real (fun j => ‖g j‖)]; ring
    _ ≤ ε*(‖cellLp g‖*‖cellLp f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (grid_l1_le g) (grid_l1_le f) Af0 (norm_nonneg _)) ε0
