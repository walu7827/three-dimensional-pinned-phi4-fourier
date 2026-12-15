import SlabHeat3D.GridCells
import SlabHeat3D.InnerBandLower
import SlabHeat3D.NullSpan
import SlabHeat3D.NullBump

/-! # M3, (stable): the interior band on the grid

Paper (proof of (stable), last step): "For nonzero smooth `ψ` supported in
`(-1,1)` … the multiplier `ψ(-2cos k₁)²` … is bounded below in norm on the
unit sphere of the two-dimensional invariant space, since its basis
functions are independent on any open set."

On every grid fine enough, with probability weights,
`∑_k ψ(-2cos k₁)⁴|a+bΩ(k)⁻¹|² ≥ λ|grid|(|a|²+|b|²)`, `λ` independent of the
grid. Two small balls where the band weight is positive and `Ω⁻¹` takes
different values carry a fixed fraction of the grid points.
-/

namespace SlabHeat3D
open MeasureTheory Set Real PacketTopology Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology

instance waveLaw_openPos : waveLaw.IsOpenPosMeasure := by
  unfold waveLaw waveHaar; infer_instance

/-- The band weight `ψ(-2cos k₁)⁴`. -/
def bandWeight (ψ : ℝ → ℝ) (w : SlabWave) : ℝ := ψ (-2*(fourier 1 w.1).re)^4

theorem bandWeight_cont {ψ : ℝ → ℝ} (hψ : Continuous ψ) : Continuous (bandWeight ψ) := by
  unfold bandWeight
  have : Continuous fun w : SlabWave => (fourier 1 w.1).re :=
    Complex.continuous_re.comp ((map_continuous (fourier 1)).comp continuous_fst)
  fun_prop

theorem fourier_coe_re (t : ℝ) : (fourier 1 (t : WaveCircle)).re=Real.cos t := by
  rw [fourier_coe_apply]
  have : 2*π*Complex.I*((1:ℤ):ℂ)*(t:ℂ)/((2*π:ℝ):ℂ)=t*Complex.I := by
    push_cast; field_simp
  rw [this,Complex.exp_mul_I]
  simp [←Complex.ofReal_cos,←Complex.ofReal_sin]

/-- Two band points with different frequencies. -/
theorem band_two_points (p : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x₀ : ℝ} (hx : x₀ ∈ Ioo (-2) 2)
    (hψ0 : ψ x₀ ≠ 0) : ∃ wA wB : SlabWave,0<bandWeight ψ wA ∧ 0<bandWeight ψ wB ∧
      (legFreq ν wA)⁻¹ ≠ (legFreq ν wB)⁻¹ := by
  set θ := arccos (-x₀/2)
  have hθ0 : 0<θ := arccos_pos.2 (by linarith [hx.1])
  have hθπ : θ<π := arccos_lt_pi.2 (by linarith [hx.2])
  have cθ : -2*cos θ=x₀ := by rw [cos_arccos (by linarith [hx.2]) (by linarith [hx.1])]; ring
  have gc : Continuous fun t : ℝ => ψ (-2*cos t) := by fun_prop
  have nz : ∀ᶠ t in 𝓝 θ,ψ (-2*cos t) ≠ 0 := gc.continuousAt.eventually_ne (by rw [cθ]; exact hψ0)
  obtain ⟨τ,τ0,hτ⟩ := Metric.eventually_nhds_iff.1 nz
  set σ := min τ (π-θ)/2
  have σ0 : 0<σ := by have : 0<min τ (π-θ) := lt_min τ0 (by linarith); positivity
  have στ : σ<τ := by have := min_le_left τ (π-θ); simp only [σ]; linarith
  have σπ : θ+σ<π := by have := min_le_right τ (π-θ); simp only [σ]; linarith
  set θ' := θ+σ
  have nz' : ψ (-2*cos θ') ≠ 0 := hτ (by rw [Real.dist_eq]; simp [θ',abs_of_pos σ0,στ])
  have cc : cos θ'<cos θ := cos_lt_cos_of_nonneg_of_le_pi hθ0.le σπ.le (by linarith)
  refine ⟨((θ:ℝ),0,0),((θ':ℝ),0,0),?_,?_,?_⟩
  · simp only [bandWeight,fourier_coe_re]; rw [cθ]; positivity
  · simp only [bandWeight,fourier_coe_re]; positivity
  · intro h
    have e := inv_inj.1 h
    have sq := congrArg (fun x => x^2) e
    simp only [legFreq,bare_frequency_square p,fourier_coe_re] at sq
    linarith

/-- A ball carries a fixed fraction of every fine grid. -/
theorem ball_fraction {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃] {w₀ : SlabWave} {ρ : ℝ}
    (mesh : 2*π/N₁+2*π/N₂+2*π/N₃<ρ/2) :
    waveLaw.real (Metric.ball w₀ (ρ/2))*((N₁*N₂*N₃:ℕ):ℝ) ≤
      ((Finset.univ.filter fun j : CellGrid N₁ N₂ N₃ => dist (cellPoint3 j) w₀<ρ).card:ℝ) := by
  classical
  set A := Finset.univ.filter fun j : CellGrid N₁ N₂ N₃ => dist (cellPoint3 j) w₀<ρ
  have G0 : (0:ℝ)<((N₁*N₂*N₃:ℕ):ℝ) := by
    have : 0<N₁*N₂*N₃ := Nat.pos_of_ne_zero (by simp [NeZero.ne])
    exact_mod_cast this
  have sub : ∀ w ∈ Metric.ball w₀ (ρ/2),cellIdx3 N₁ N₂ N₃ w ∈ A := by
    intro w hw
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
    have := dist_cellIdx3_le (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) w
    calc dist (cellPoint3 (cellIdx3 N₁ N₂ N₃ w)) w₀ ≤ dist (cellPoint3 (cellIdx3 N₁ N₂ N₃ w)) w+dist w w₀ :=
          dist_triangle _ _ _
      _ < ρ/2+ρ/2 := by rw [dist_comm]; exact add_lt_add_of_le_of_lt (by linarith) hw
      _ = ρ := by ring
  have I := integral_cellIdx3 (E:=ℝ) (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => if j ∈ A then (1:ℝ) else 0)
  rw [Finset.sum_boole,smul_eq_mul] at I
  have mono : waveLaw.real (Metric.ball w₀ (ρ/2)) ≤
      ∫ w,(fun j => if j ∈ A then (1:ℝ) else 0) (cellIdx3 N₁ N₂ N₃ w) ∂waveLaw := by
    rw [←integral_indicator_one measurableSet_ball]
    refine integral_mono (integrable_const (1:ℝ) |>.indicator measurableSet_ball)
      (cell_integrable (μ:=waveLaw) (cellIdx3_measurable N₁ N₂ N₃)
        (fun j => if j ∈ A then (1:ℝ) else 0)) fun w => ?_
    by_cases hw : w ∈ Metric.ball w₀ (ρ/2)
    · simp [indicator_of_mem hw,sub w hw]
    · rw [indicator_of_notMem hw]; dsimp only; split_ifs <;> norm_num
  rw [I] at mono
  have : (Finset.univ.filter fun j => j ∈ A).card=A.card := by congr 1; ext j; simp
  rw [this] at mono
  rw [le_inv_mul_iff₀ G0] at mono
  linarith

/-- **The interior band on the grid**: uniformly in fine grids,
`∑ ψ(-2cos k₁)⁴|a+bΩ⁻¹|² ≥ λ|grid|(|a|²+|b|²)`. -/
theorem band_grid_lower (p : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {x₀ : ℝ} (hx : x₀ ∈ Ioo (-2) 2)
    (hψ0 : ψ x₀ ≠ 0) : ∃ lam : ℝ,0<lam ∧ ∃ h₀ : ℝ,0<h₀ ∧
      ∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],2*π/N₁+2*π/N₂+2*π/N₃<h₀ →
        ∀ a b : ℂ,lam*((N₁*N₂*N₃:ℕ):ℝ)*(‖a‖^2+‖b‖^2) ≤
          ∑ j : CellGrid N₁ N₂ N₃,bandWeight ψ (cellPoint3 j)*‖a+b*(legFreq ν (cellPoint3 j))⁻¹‖^2 := by
  obtain ⟨wA,wB,hA,hB,hr⟩ := band_two_points p hψ hx hψ0
  set r : SlabWave → ℝ := fun w => (legFreq ν w)⁻¹
  have rc : Continuous r := (legFreq_cont ν).inv₀ fun w => (legFreq_pos p w).ne'
  have Wc := bandWeight_cont hψ
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn rc.continuousOn
  set c₀ := min (bandWeight ψ wA) (bandWeight ψ wB)/2
  have c0 : 0<c₀ := by have := lt_min hA hB; positivity
  set δ := |r wA-r wB|/3
  have δ0 : 0<δ := by have : 0 < |r wA-r wB| := abs_pos.2 (sub_ne_zero.2 hr); positivity
  -- continuity radii
  have near (w₀ : SlabWave) (hw : c₀<bandWeight ψ w₀) :
      ∃ ρ>0,∀ w,dist w w₀<ρ → c₀ ≤ bandWeight ψ w ∧ |r w-r w₀|<δ := by
    have e1 : ∀ᶠ w in 𝓝 w₀,c₀<bandWeight ψ w := Wc.continuousAt.eventually (lt_mem_nhds hw)
    have e2 : ∀ᶠ w in 𝓝 w₀,|r w-r w₀|<δ := by
      have := (rc.continuousAt (x:=w₀)).eventually (Metric.ball_mem_nhds (r w₀) δ0)
      filter_upwards [this] with w hw; rwa [Real.dist_eq] at hw
    obtain ⟨ρ,ρ0,hρ⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    exact ⟨ρ,ρ0,fun w hw => ⟨(hρ hw).1.le,(hρ hw).2⟩⟩
  have cA : c₀<bandWeight ψ wA := by
    have := min_le_left (bandWeight ψ wA) (bandWeight ψ wB); simp only [c₀]; linarith
  have cB : c₀<bandWeight ψ wB := by
    have := min_le_right (bandWeight ψ wA) (bandWeight ψ wB); simp only [c₀]; linarith
  obtain ⟨ρA,ρA0,hρA⟩ := near wA cA
  obtain ⟨ρB,ρB0,hρB⟩ := near wB cB
  set ρ := min ρA ρB
  have ρ0 : 0<ρ := lt_min ρA0 ρB0
  set φ := min (waveLaw.real (Metric.ball wA (ρ/2))) (waveLaw.real (Metric.ball wB (ρ/2)))
  have φ0 : 0<φ := by
    have pA : 0<waveLaw.real (Metric.ball wA (ρ/2)) :=
      ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero _ (Metric.nonempty_ball.2 (by positivity)))
        (measure_ne_top _ _)
    have pB : 0<waveLaw.real (Metric.ball wB (ρ/2)) :=
      ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero _ (Metric.nonempty_ball.2 (by positivity)))
        (measure_ne_top _ _)
    exact lt_min pA pB
  have φ1 : φ ≤ 1 := (min_le_left _ _).trans measureReal_le_one
  refine ⟨bandConst c₀ φ δ R,bandConst_pos c0 φ0 δ0,ρ/2,by positivity,fun N₁ N₂ N₃ _ _ _ mesh a b => ?_⟩
  classical
  set A := Finset.univ.filter fun j : CellGrid N₁ N₂ N₃ => dist (cellPoint3 j) wA<ρ
  set B := Finset.univ.filter fun j : CellGrid N₁ N₂ N₃ => dist (cellPoint3 j) wB<ρ
  have inA (j) (hj : j ∈ A) := hρA (cellPoint3 j)
    (lt_of_lt_of_le (Finset.mem_filter.1 hj).2 (min_le_left _ _))
  have inB (j) (hj : j ∈ B) := hρB (cellPoint3 j)
    (lt_of_lt_of_le (Finset.mem_filter.1 hj).2 (min_le_right _ _))
  have sep : ∀ x ∈ A,∀ y ∈ B,δ ≤ |r (cellPoint3 x)-r (cellPoint3 y)| := by
    intro x hx y hy
    have a1 := (inA x hx).2
    have b1 := (inB y hy).2
    have : |r wA-r wB| ≤ |r (cellPoint3 x)-r wA|+|r (cellPoint3 x)-r (cellPoint3 y)|+
        |r (cellPoint3 y)-r wB| := by
      calc |r wA-r wB|=|-(r (cellPoint3 x)-r wA)+(r (cellPoint3 x)-r (cellPoint3 y))+
            (r (cellPoint3 y)-r wB)| := by ring_nf
        _ ≤ _ := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
    simp only [δ] at a1 b1 ⊢; linarith
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hA hB
    have := sep j hA j hB
    rw [sub_self,abs_zero] at this; linarith
  have card : Fintype.card (CellGrid N₁ N₂ N₃)=N₁*N₂*N₃ := by
    simp [CellGrid,Fintype.card_prod,ZMod.card,mul_assoc]
  have fA : φ*Fintype.card (CellGrid N₁ N₂ N₃) ≤ A.card := by
    rw [card]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (ball_fraction (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (w₀:=wA) (ρ:=ρ) (by linarith))
  have fB : φ*Fintype.card (CellGrid N₁ N₂ N₃) ≤ B.card := by
    rw [card]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (ball_fraction (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (w₀:=wB) (ρ:=ρ) (by linarith))
  have main := band_invariant_lower (fun j => bandWeight ψ (cellPoint3 j)) (fun j => r (cellPoint3 j))
    (fun j => by unfold bandWeight; positivity) c0 φ0 φ1 δ0 (fun j => hR _ (mem_univ _))
    (fun j hj => (inA j hj).1) (fun j hj => (inB j hj).1) dis fA fB sep a b
  rw [card] at main
  simpa [r] using main

end
end SlabHeat3D
