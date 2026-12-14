import SlabHeat3D.SpecCount

/-! # M3, Lemma st-spec: norm and amplitudes of the eigenvectors

Paper (proof of Lemma st-spec): "The input has squared norm
`N/2+sin(2φ)/(2sinθ)`, with remainder `O(1/ε)` at the low end and `O(ε)` at
the high end, and `‖y-u‖_∞ ≤ Cε` in the slab, so `‖y‖₂ ≍ √N` as
`Nε→∞`. … For the amplitudes, `|cosφ| ≤ C min(1,θ/ε)` at the low end; at
the high end the half-integer cosine vanishes at `π` and
`|φ| ≤ Cε(π-θ)`. With the mirror this gives
`|u_i| ≤ C(1+min(i,n-i))d_j`. The maximum norm with this layer weight
again makes `D_θ` bounded, the Neumann series transfers the bound to `y`,
and normalization gives the claim."

The layer weight is used in the form `1+i` (the weighted norm of
`SpecAngle`); the mirror parity of the solution then gives
`1+min(i,n-i)`.
-/

namespace SlabHeat3D
open Real Set Matrix Finset

noncomputable section

/-! ### The squared norm of the input -/

theorem cos_sq_sum (θ φ : ℝ) (N : ℕ) :
    2*sin θ*∑ i ∈ range N,cos (((i:ℝ)+1/2)*θ-φ)^2=
      N*sin θ+(sin (2*N*θ-2*φ)+sin (2*φ))/2 := by
  induction N with
  | zero => simp [sin_neg]
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih,cos_sq]
    set a := ((N:ℝ)+1/2)*θ-φ
    have e1 : 2*((N+1:ℕ):ℝ)*θ-2*φ=2*a+θ := by simp only [a]; push_cast; ring
    have e2 : 2*(N:ℝ)*θ-2*φ=2*a-θ := by simp only [a]; ring
    rw [e1,e2,sin_add,sin_sub]
    push_cast; ring

theorem cos_sq_sum_quant {θ φ : ℝ} {N j : ℕ} (hq : N*θ-2*φ=j*π) :
    2*sin θ*∑ i ∈ range N,cos (((i:ℝ)+1/2)*θ-φ)^2=N*sin θ+sin (2*φ) := by
  rw [cos_sq_sum]
  have : 2*(N:ℝ)*θ-2*φ=2*φ+j*(2*π) := by linear_combination 2*hq
  rw [this,sin_add_nat_mul_two_pi]; ring

/-! ### The constants -/

/-- The constant in `|sin 2φ| ≤ C sinθ/ε`. -/
def sinConst (c0 L : ℝ) : ℝ := 4*π/c0+π/(2*theta1 c0 L)+1/2
/-- The constant in `|u_i| ≤ C(1+i)d`. -/
def ampConst (c0 L : ℝ) : ℝ := 4/c0+1/theta1 c0 L+2
/-- `d=min(1,θ/ε,π-θ)`. -/
def dWeight (ε θ : ℝ) : ℝ := min 1 (min (θ/ε) (π-θ))

variable {ε B L c0 : ℝ} {bc bs : ℝ → ℝ}

theorem PhaseHyp.sinConst_nonneg (h : PhaseHyp ε B L c0 bc bs) : 0 ≤ sinConst c0 L := by
  unfold sinConst; have := h.c0_pos; have := h.theta1_pos; have := pi_pos; positivity

theorem PhaseHyp.ampConst_pos (h : PhaseHyp ε B L c0 bc bs) : 0<ampConst c0 L := by
  unfold ampConst; have := h.c0_pos; have := h.theta1_pos; positivity

theorem PhaseHyp.cos_phase_low (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0<θ) (h1 : θ ≤ theta1 c0 L) :
    π-2*phase ε bc bs θ ≤ 8*θ/(ε*c0) ∧ 0 ≤ π-2*phase ε bc bs θ := by
  have a := h.phase_low_ge h0 h1
  have b := (abs_lt.mp (phase_abs_lt ε bc bs θ)).2
  constructor
  · have : 8*θ/(ε*c0)=2*(4*θ/(ε*c0)) := by ring
    linarith
  · linarith

/-- `|sin 2φ| ≤ C sinθ/ε` on `(0,π)`. -/
theorem PhaseHyp.sin_two_phase (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0<θ) (hπ : θ<π) :
    |sin (2*phase ε bc bs θ)| ≤ sinConst c0 L/ε*sin θ := by
  have hε := h.ε_pos
  have hc0 := h.c0_pos
  have t1 := h.theta1_pos
  have tl := theta1_le c0 L
  have sθ : 0<sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have pp := pi_pos
  have A0 : 0 ≤ 4*π/c0 := by positivity
  have A1 : 0 ≤ π/(2*theta1 c0 L) := by positivity
  have spl : sinConst c0 L/ε*sin θ=(4*π/c0)/ε*sin θ+(π/(2*theta1 c0 L))/ε*sin θ+(1/2)/ε*sin θ := by
    unfold sinConst; ring
  rw [spl]
  have n0 : 0 ≤ (4*π/c0)/ε*sin θ := by positivity
  have n1 : 0 ≤ (π/(2*theta1 c0 L))/ε*sin θ := by positivity
  have n2 : 0 ≤ (1/2)/ε*sin θ := by positivity
  by_cases c1 : θ ≤ theta1 c0 L
  · obtain ⟨u,u0⟩ := h.cos_phase_low h0 c1
    have s1 : |sin (2*phase ε bc bs θ)| ≤ 8*θ/(ε*c0) := by
      rw [← sin_pi_sub]
      exact abs_sin_le_abs.trans (by rw [abs_of_nonneg u0]; exact u)
    have ms : 2/π*θ ≤ sin θ := mul_le_sin h0.le (by linarith)
    have : 8*θ/(ε*c0) ≤ (4*π/c0)/ε*sin θ := by
      have e : 8*θ/(ε*c0)=(4*π/c0)/ε*(2/π*θ) := by field_simp; ring
      rw [e]; gcongr
    linarith
  · push Not at c1
    by_cases c2 : θ ≤ π/2
    · have s1 := abs_sin_le_one (2*phase ε bc bs θ)
      have ms : 2/π*θ ≤ sin θ := mul_le_sin h0.le c2
      have : 1 ≤ (π/(2*theta1 c0 L))/ε*sin θ := by
        have q : 1 ≤ π/(2*theta1 c0 L)*sin θ := by
          rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
          have : 2/π*theta1 c0 L ≤ 2/π*θ := by gcongr
          have e : π*(2/π*theta1 c0 L)=2*theta1 c0 L := by field_simp
          nlinarith
        calc (1:ℝ) ≤ π/(2*theta1 c0 L)*sin θ := q
          _ ≤ π/(2*theta1 c0 L)*sin θ/ε := by
              rw [le_div_iff₀ hε]
              have : 0 ≤ π/(2*theta1 c0 L)*sin θ := by positivity
              nlinarith [h.ε_le]
          _ = _ := by ring
      linarith
    · push Not at c2
      have a := h.phase_high_abs c2.le hπ.le
      have s1 : |sin (2*phase ε bc bs θ)| ≤ 2*(4*ε*L/π*(π-θ)) := by
        refine abs_sin_le_abs.trans ?_
        rw [abs_mul,abs_two]; linarith
      have ms : 2/π*(π-θ) ≤ sin θ := by
        rw [← sin_pi_sub]; exact mul_le_sin (by linarith) (by linarith)
      have e : 2*(4*ε*L/π*(π-θ))=4*(ε*L)*(2/π*(π-θ)) := by field_simp
      have q : 2*(4*ε*L/π*(π-θ)) ≤ 1/2*sin θ := by
        rw [e]
        have : 0 ≤ 2/π*(π-θ) := mul_nonneg (by positivity) (by linarith)
        have := h.small
        nlinarith
      have : 1/2*sin θ ≤ (1/2)/ε*sin θ := by
        rw [show (1/2)/ε*sin θ=(1/2*sin θ)/ε by ring,le_div_iff₀ hε]; nlinarith [h.ε_le]
      linarith

/-- **The squared norm of the input**: `Σu_i² ≥ N/2-C/(2ε)`. -/
theorem PhaseHyp.input_sq (h : PhaseHyp ε B L c0 bc bs) {N j : ℕ} {θ : ℝ} (h0 : 0<θ) (hπ : θ<π)
    (hq : N*θ-2*phase ε bc bs θ=j*π) :
    (N:ℝ)/2-sinConst c0 L/(2*ε) ≤ ∑ i ∈ range N,cos (((i:ℝ)+1/2)*θ-phase ε bc bs θ)^2 := by
  have e := cos_sq_sum_quant hq
  have b := h.sin_two_phase h0 hπ
  have sθ : 0<sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have := neg_abs_le (sin (2*phase ε bc bs θ))
  have hε := h.ε_pos
  have k : sinConst c0 L/(2*ε)*(2*sin θ)=sinConst c0 L/ε*sin θ := by field_simp
  have : ((N:ℝ)/2-sinConst c0 L/(2*ε))*(2*sin θ) ≤
      (∑ i ∈ range N,cos (((i:ℝ)+1/2)*θ-phase ε bc bs θ)^2)*(2*sin θ) := by
    rw [sub_mul,k]; nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- **Amplitude of the input**: `|cos((i+½)θ-φ)| ≤ C(1+i)min(1,θ/ε,π-θ)`. -/
theorem PhaseHyp.input_amp (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0<θ) (hπ : θ<π) (i : ℕ) :
    |cos (((i:ℝ)+1/2)*θ-phase ε bc bs θ)| ≤ ampConst c0 L*((i:ℝ)+1)*dWeight ε θ := by
  have hε := h.ε_pos
  have hc0 := h.c0_pos
  have t1 := h.theta1_pos
  have tl := theta1_le c0 L
  have pp := pi_pos
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have A := h.ampConst_pos
  set φ := phase ε bc bs θ
  set u := cos (((i:ℝ)+1/2)*θ-φ)
  have Aeq : ampConst c0 L=4/c0+1/theta1 c0 L+2 := rfl
  unfold dWeight
  rw [mul_min_of_nonneg _ _ (by positivity),mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ (le_min ?_ ?_)
  · -- `≤ 1`
    refine (abs_cos_le_one _).trans ?_
    rw [mul_one,Aeq]
    have : 0 ≤ 4/c0 := by positivity
    have : 0 ≤ 1/theta1 c0 L := by positivity
    nlinarith
  · -- low end: `θ/ε`
    have c : |cos φ| ≤ (4/c0+1/theta1 c0 L)*(θ/ε) := by
      by_cases c1 : θ ≤ theta1 c0 L
      · obtain ⟨a,a0⟩ := h.cos_phase_low h0 c1
        have : |cos φ| ≤ 4*θ/(ε*c0) := by
          rw [← sin_pi_div_two_sub]
          refine abs_sin_le_abs.trans ?_
          rw [abs_of_nonneg (by linarith)]
          have : 8*θ/(ε*c0)=2*(4*θ/(ε*c0)) := by ring
          linarith
        refine this.trans ?_
        have e : 4*θ/(ε*c0)=4/c0*(θ/ε) := by field_simp
        rw [e]; have : 0 ≤ 1/theta1 c0 L*(θ/ε) := by positivity
        nlinarith
      · push Not at c1
        refine (abs_cos_le_one _).trans ?_
        have : 1 ≤ 1/theta1 c0 L*(θ/ε) := by
          rw [div_mul_div_comm,one_mul,le_div_iff₀ (by positivity),one_mul]
          nlinarith [h.ε_le]
        have : 0 ≤ 4/c0*(θ/ε) := by positivity
        nlinarith
    have d : |u-cos (-φ)| ≤ |((i:ℝ)+1/2)*θ| := by
      have := abs_cos_sub_cos_le (((i:ℝ)+1/2)*θ-φ) (-φ)
      rwa [show ((i:ℝ)+1/2)*θ-φ-(-φ)=((i:ℝ)+1/2)*θ by ring] at this
    rw [cos_neg] at d
    have x : |((i:ℝ)+1/2)*θ| ≤ ((i:ℝ)+1)*(θ/ε) := by
      rw [abs_of_nonneg (by positivity)]
      have : θ ≤ θ/ε := by rw [le_div_iff₀ hε]; nlinarith [h.ε_le]
      nlinarith
    have tri : |u| ≤ |cos φ|+|u-cos φ| := by
      have := abs_add_le (cos φ) (u-cos φ); simp only [add_sub_cancel] at this; linarith
    have : (4/c0+1/theta1 c0 L)*(θ/ε) ≤ (4/c0+1/theta1 c0 L)*((i:ℝ)+1)*(θ/ε) := by
      have : 0 ≤ (4/c0+1/theta1 c0 L)*(θ/ε) := by positivity
      nlinarith
    rw [Aeq]
    have : 0 ≤ θ/ε := by positivity
    nlinarith
  · -- high end: `π-θ`
    set τ := π-θ
    have τ0 : 0<τ := by simp only [τ]; linarith
    have z : cos (((i:ℝ)+1/2)*π)=0 := by rw [cos_eq_zero_iff]; exact ⟨i,by push_cast; ring⟩
    have d := abs_cos_sub_cos_le (((i:ℝ)+1/2)*θ-φ) (((i:ℝ)+1/2)*π)
    rw [z,sub_zero] at d
    have e : ((i:ℝ)+1/2)*θ-φ-((i:ℝ)+1/2)*π=-(((i:ℝ)+1/2)*τ+φ) := by simp only [τ]; ring
    rw [e,abs_neg] at d
    have d' : |u| ≤ ((i:ℝ)+1/2)*τ+|φ| := d.trans ((abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by positivity)]))
    by_cases c : π/2 ≤ θ
    · have a := h.phase_high_abs c hπ.le
      have : 4*ε*L/π*τ ≤ τ := by
        have hs := h.small
        rw [div_mul_eq_mul_div,div_le_iff₀ pp]
        have := pi_gt_three
        nlinarith
      have : |u| ≤ 2*((i:ℝ)+1)*τ := by nlinarith
      rw [Aeq]
      have : 0 ≤ (4/c0+1/theta1 c0 L)*((i:ℝ)+1)*τ := by positivity
      nlinarith
    · push Not at c
      have : 1 ≤ τ := by simp only [τ]; linarith [pi_gt_three]
      refine (abs_cos_le_one _).trans ?_
      rw [Aeq]
      have : 0 ≤ (4/c0+1/theta1 c0 L)*((i:ℝ)+1)*τ := by positivity
      nlinarith

/-! ### The solution: maximum norm, layer weight, mirror, normalization -/

theorem duhamelConst_nonneg {s C : ℝ} (hC : 0 ≤ C) : 0 ≤ duhamelConst s C := by
  unfold duhamelConst
  have : 0 ≤ ∑' k : ℕ,((k:ℝ)+1)*Real.exp (-s)^k := tsum_nonneg fun k => by positivity
  have : 0 ≤ ∑' k : ℕ,Real.exp (-s)^k := tsum_nonneg fun k => by positivity
  positivity

/-- `‖y-u‖_∞ ≤ 2|ε|C` in the slab for a bounded input. -/
theorem slab_sup {N : ℕ} {s C θ ε : ℝ} (hs : 0<s) (hC : 0 ≤ C) {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hq : |ε| * rowConst s C ≤ 1/2) (hD : |ε| * duhamelConst s C ≤ 1/2)
    {u : ℤ → ℝ} (hu : ∀ i,|u i| ≤ 1) (i : Fin N) :
    |slabSolve θ ε W (mirrorMat W) u i-u (i:ℕ)| ≤ 2*(|ε| * duhamelConst s C) := by
  set Y := slabSolve θ ε W (mirrorMat W) u
  set T := duhamelMatrix θ W (mirrorMat W)
  set D := duhamelConst s C
  have D0 : 0 ≤ D := duhamelConst_nonneg hC
  have fix := slabSolve_fix θ ε hs hC hW hq u
  have comp (i : Fin N) : |(T *ᵥ Y) i| ≤ D*‖Y‖ := by
    have rs := duhamelRow_sum_le hs hC θ hW (mirror_decay hW) (i:=((i:ℕ):ℤ)) (by omega) (by have := i.isLt; omega)
    calc |(T *ᵥ Y) i| = |∑ j,T i j*Y j| := rfl
      _ ≤ ∑ j,|T i j| *‖Y‖ := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
          rw [abs_mul]; gcongr; exact norm_le_pi_norm Y j
      _ = (∑ j,|T i j|)*‖Y‖ := by rw [sum_mul]
      _ ≤ D*‖Y‖ := by gcongr; exact rs
  have Yi (i : Fin N) : Y i=u (i:ℕ)+ε*(T *ᵥ Y) i := by
    rw [show Y i=(slabVec N u+ε • (T *ᵥ Y)) i from congrFun fix i]
    rfl
  have nY : ‖Y‖ ≤ 2 := by
    have : ‖Y‖ ≤ 1+|ε| *(D*‖Y‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs,Yi i]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := hu (i:ℕ); have := comp i
      gcongr
    have := norm_nonneg Y
    nlinarith
  rw [Yi i,add_sub_cancel_left,abs_mul]
  calc |ε| *|(T *ᵥ Y) i| ≤ |ε| *(D*2) := by
        gcongr; exact (comp i).trans (by gcongr)
    _ = 2*(|ε| *D) := by ring

/-- **Lemma st-spec, normalized eigenvector.** At a frequency `θ` with
`Nθ-2φ(θ)=jπ` there is a unit vector `ψ` with
`(P+2cosθ)ψ=-ε(W^L+W^R)ψ` and
`|ψ_i| ≤ C(1+min(i,n-i))d/√N`, `d=min(1,θ/ε,π-θ)`. -/
theorem st_spec_vector {N : ℕ} {s C ε c0 : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (WL : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hL : ∀ θ k j,|WL θ k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hLip : ∀ θ θ' k j,|WL θ k j-WL θ' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    (hpos : 2*c0 ≤ ∑ j,∑ k,WL 0 k j) (hc0 : 0<c0)
    (hε : 0<ε) (hε1 : ε ≤ 1) (hq : ε*rowConst s C ≤ 1/2) (hsm : ε*endLip s C ε ≤ 1/8)
    (hc : 4*ε*rowConst s C^2 ≤ c0) (hD : ε*duhamelConst s C ≤ 1/32)
    (hNs : 4*sinConst c0 (endLip s C ε)/ε ≤ N)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {j : ℕ} (e : N*θ-2*endPhase θ ε (WL θ) (mirrorMat (WL θ))=j*π) :
    ∃ ψ : Fin N → ℝ,(∑ i,ψ i^2)=1 ∧
      (pathMatrix N-(-2*cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ψ=
        -(ε • ((WL θ+mirrorMat (WL θ)) *ᵥ ψ)) ∧
      ∀ i : Fin N,|ψ i| ≤ 4*ampConst c0 (endLip s C ε)*
        (1+(min (i:ℕ) (N-1-(i:ℕ)) : ℕ))*dWeight ε θ/√(N:ℝ) := by
  have h := endB_phaseHyp hs hC WL hL hLip hpos hc0 hε hε1 hq hsm hc
  set L := endLip s C ε
  set W := WL θ
  set φ := endPhase θ ε W (mirrorMat W)
  have φe : φ=phase ε (fun θ => endB θ ε (WL θ) (mirrorMat (WL θ)) (cosInput θ))
      (fun θ => endB θ ε (WL θ) (mirrorMat (WL θ)) (sinInput θ)) θ := rfl
  set u := phaseInput θ φ
  set y := fullSolve θ ε W (mirrorMat W) u
  set Y := slabVec N y
  have aε : |ε|=ε := abs_of_pos hε
  have hq' : |ε| * rowConst s C ≤ 1/2 := by rw [aε]; exact hq
  have D0 := duhamelConst_nonneg (s:=s) hC
  have hD' : |ε| *duhamelConst s C<1 := by rw [aε]; linarith
  have hD2 : |ε| *duhamelConst s C ≤ 1/2 := by rw [aε]; linarith
  have eig := quantized_eigenvector θ ε hs hC (hL θ) (mirror_decay (hL θ)) hD' (fun _ _ => rfl)
    (lt_of_lt_of_le (by linarith [hθ.1]) (h.dEnd_ge hθ.1.le hθ.2.le)) e
  have YS : Y=slabSolve θ ε W (mirrorMat W) u :=
    (fullSolve_fixed θ ε W (mirrorMat W) hs hC (hL θ) (mirror_decay (hL θ)) hD' u).1
  have uf (i : ℕ) : u i=cos (((i:ℝ)+1/2)*θ-φ) := by simp [u,phaseInput]
  have hu (i : ℤ) : |u i| ≤ 1 := abs_cos_le_one _
  -- the squared norm
  have sup (i : Fin N) : |Y i-u (i:ℕ)| ≤ 2*(ε*duhamelConst s C) := by
    have := slab_sup (θ:=θ) hs hC (hL θ) hq' hD2 hu i
    rw [aε] at this; rw [YS]; exact this
  have usq := h.input_sq (N:=N) (j:=j) hθ.1 hθ.2 (by rw [← φe]; exact e)
  rw [← φe] at usq
  have Ssum : (∑ i : Fin N,u ((i:ℕ):ℤ)^2)=∑ i ∈ range N,cos (((i:ℝ)+1/2)*θ-φ)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => u (i:ℤ)^2)]
    exact sum_congr rfl fun i _ => by rw [uf]
  have termwise (i : Fin N) : u (i:ℕ)^2-4*(ε*duhamelConst s C) ≤ Y i^2 := by
    have a := sup i; have b := hu (i:ℕ)
    have : |u (i:ℕ)| *|Y i-u (i:ℕ)| ≤ 1*(2*(ε*duhamelConst s C)) :=
      mul_le_mul b a (abs_nonneg _) zero_le_one
    have : -(|u (i:ℕ)| *|Y i-u (i:ℕ)|) ≤ u (i:ℕ)*(Y i-u (i:ℕ)) := by
      rw [← abs_mul]; exact neg_abs_le _
    nlinarith [sq_nonneg (Y i-u (i:ℕ))]
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have SY : (N:ℝ)/4 ≤ ∑ i,Y i^2 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => termwise i
    rw [sum_sub_distrib,Ssum,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    have q : sinConst c0 L/(2*ε) ≤ N/8 := by
      rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε] at hNs; nlinarith
    have : (N:ℝ)*(4*(ε*duhamelConst s C)) ≤ N/8 := by nlinarith
    linarith
  -- positivity of the norm
  have Npos : (0:ℝ)<N := by
    have : 0<sinConst c0 L := by
      unfold sinConst; have := h.theta1_pos; have := pi_pos; positivity
    have : 0<4*sinConst c0 L/ε := by positivity
    linarith
  have Spos : 0<∑ i,Y i^2 := lt_of_lt_of_le (by linarith) SY
  set S := ∑ i,Y i^2
  have sqS : √(N:ℝ)/2 ≤ √S := by
    rw [show √(N:ℝ)/2=√((N:ℝ)/4) by
      rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt SY
  -- the layer-weighted bound
  have hA := h.ampConst_pos
  have d0 : 0 ≤ dWeight ε θ := by
    unfold dWeight
    exact le_min zero_le_one (le_min (div_nonneg hθ.1.le hε.le) (by linarith [hθ.2]))
  have wu : wn (slabVec N u) ≤ ampConst c0 L*dWeight ε θ :=
    wn_le (by positivity) fun i => by
      simp only [slabVec]; rw [uf]
      have := h.input_amp hθ.1 hθ.2 (i:ℕ)
      rw [← φe] at this
      linarith [show ampConst c0 L*(((i:ℕ):ℝ)+1)*dWeight ε θ=ampConst c0 L*dWeight ε θ*(((i:ℕ):ℝ)+1) by ring]
  have wY : wn Y ≤ 2*(ampConst c0 L*dWeight ε θ) := by
    have := wn_fix (rowConst_nonneg hC) (matrix_wsum θ hs hC (hL θ)) hq'
      (slabSolve_fix θ ε hs hC (hL θ) hq' u)
    rw [YS]; linarith
  have mir := fullSolve_mirror θ ε hs hC (hL θ) (mirror_decay (hL θ)) hD' (fun _ _ => rfl) u
    (phaseInput_mirror e)
  have Yamp (i : Fin N) : |Y i| ≤ 2*ampConst c0 L*dWeight ε θ*(1+(min (i:ℕ) (N-1-(i:ℕ)) : ℕ)) := by
    have l := abs_le_wn Y i
    have r := abs_le_wn Y (Fin.rev i)
    have ev : Y (Fin.rev i)=(-1)^j*Y i := by
      simp only [Y,slabVec]
      rw [← mir]; congr 1; simp only [Fin.val_rev]; have := i.isLt; omega
    rw [ev,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at r
    have W0 : 0 ≤ wn Y := wn_nonneg Y
    rcases le_total (i:ℕ) (N-1-(i:ℕ)) with c|c
    · rw [min_eq_left c]; push_cast
      calc |Y i| ≤ wn Y*(((i:ℕ):ℝ)+1) := l
        _ ≤ 2*(ampConst c0 L*dWeight ε θ)*(((i:ℕ):ℝ)+1) := by gcongr
        _ = _ := by ring
    · rw [min_eq_right c]
      have rv : ((Fin.rev i:ℕ):ℝ)=((N-1-(i:ℕ) : ℕ):ℝ) := by
        congr 1; simp only [Fin.val_rev]; omega
      rw [rv] at r
      calc |Y i| ≤ wn Y*(((N-1-(i:ℕ) : ℕ):ℝ)+1) := r
        _ ≤ 2*(ampConst c0 L*dWeight ε θ)*(((N-1-(i:ℕ) : ℕ):ℝ)+1) := by gcongr
        _ = _ := by push_cast; ring
  -- normalization
  refine ⟨(1/√S) • Y,?_,?_,fun i => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    rw [div_pow,Real.sq_sqrt Spos.le,one_pow]; field_simp; rfl
  · rw [Matrix.mulVec_smul,Matrix.mulVec_smul,eig,smul_comm,smul_neg]
  · simp only [Pi.smul_apply,smul_eq_mul]
    have sN : 0<√(N:ℝ) := Real.sqrt_pos.mpr Npos
    have sS : 0<√S := Real.sqrt_pos.mpr Spos
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/√S),one_div_mul_eq_div,div_le_div_iff₀ sS sN]
    have a := Yamp i
    have m0 : (0:ℝ) ≤ 1+((min (i:ℕ) (N-1-(i:ℕ)) : ℕ):ℝ) := by positivity
    have k : 0 ≤ 2*ampConst c0 L*dWeight ε θ*(1+((min (i:ℕ) (N-1-(i:ℕ)) : ℕ):ℝ)) := by positivity
    calc |Y i| *√(N:ℝ) ≤ 2*ampConst c0 L*dWeight ε θ*(1+((min (i:ℕ) (N-1-(i:ℕ)) : ℕ):ℝ))*√(N:ℝ) := by gcongr
      _ ≤ 2*ampConst c0 L*dWeight ε θ*(1+((min (i:ℕ) (N-1-(i:ℕ)) : ℕ):ℝ))*(2*√S) := by gcongr; linarith
      _ = _ := by ring

end
end SlabHeat3D
