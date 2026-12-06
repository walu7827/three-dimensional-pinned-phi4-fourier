import SlabHeat3D.RoundTripGreenError
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace SlabHeat3D
open Complex Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem ballistic_round_trip_order {η B q : ℝ} (he : 0<η) (hq : 0<q) (q1 : q<1) :
    ∃ J : ℕ,0<J ∧ ∀ (n : ℕ) (t : ℝ),t≤B*n →
    Real.exp (η*t)*(q^(2*n-4*(n/5)))^J≤Real.exp (-(n:ℝ)) := by
  have neg := Real.log_neg hq q1
  obtain ⟨j,hj⟩ := exists_nat_ge ((η*B+1)/(-Real.log q))
  let J := j+1
  have js : η*B+1≤(J:ℝ)*(-Real.log q) := by
    apply (div_le_iff₀ (neg_pos.mpr neg)).mp; exact hj.trans (by dsimp only [J]; push_cast; linarith)
  refine ⟨J,by dsimp only [J]; omega,?_⟩
  intro n t ht
  have p := pow_le_pow_of_le_one hq.le q1.le (by omega : n≤2*n-4*(n/5))
  have id : (q^n)^J=Real.exp (((J:ℝ)*(n:ℝ))*Real.log q) := by
    rw [mul_assoc,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq]
  calc
    _ ≤ Real.exp (η*t)*(q^n)^J := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p _) (Real.exp_pos _).le
    _ = Real.exp (η*t+((J:ℝ)*(n:ℝ))*Real.log q) := by rw [id,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht he.le,mul_le_mul_of_nonneg_right js (Nat.cast_nonneg n)])

def verticalPoint (x y : ℝ) : ℂ := ⟨x,y⟩

/-- Ballistic truncation with J chosen before n and M. The contour estimate
keeps the 1/z factor; the static estimate uses the undivided resolvent. -/
theorem ballistic_mirror_error_on_narrow_lines {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E K : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (k : Face M) (i j : Fin (n+1)) (t : ℝ), 0≤t → t≤B*n →
    let d := slabBulkMass hν hε hs n M k
    let err := fun z ρ => (slabModePencil hν hε hs n M k z)⁻¹ i j-finiteMirrorGreen hν hε hs n M k z ρ i j J
    (∀ ρ,ρ≠0 → ‖ρ‖≤1 → bulkRelation d 0 ρ → ‖err 0 ρ‖≤K*Real.exp (-(n:ℝ))) ∧
    ∀ (x y : ℝ), |x|=η → ∀ ρ,ρ≠0 → ‖ρ‖≤1 → bulkRelation d (verticalPoint x y) ρ →
    ‖Complex.exp (verticalPoint x y*t)*err (verticalPoint x y) ρ/verticalPoint x y‖≤
      K*Real.exp (-(n:ℝ))*(1+y^2)⁻¹ := by
  obtain ⟨σ,sp,choose⟩ := uniform_mirror_green_error_on_narrow_lines hν
  refine ⟨σ,sp,?_⟩
  intro η he inside
  obtain ⟨E,C,L,q,hE,small,hC,hL,hq,q1,N,approx⟩ := choose η he inside
  obtain ⟨J,jp,order⟩ := ballistic_round_trip_order he hq q1
  let K₀ := L*C^J
  let K := K₀*(1+η⁻¹)
  have k0 : 0<K₀ := by dsimp only [K₀]; positivity
  have kp : 0<K := by dsimp only [K]; positivity
  refine ⟨E,K,hE,small,kp,J,N,jp,?_⟩
  intro n M inst hn ε hε heps hs k i j t ht htime d err
  have num (z ρ : ℂ) (line : |z.re|=η ∨ z=0) (hρ : ρ≠0) (hr : ‖ρ‖≤1) (rel : bulkRelation d z ρ)
      (s : ℝ) (hs' : s≤B*n) :
      Real.exp (η*s)*((1+‖z‖)^2*‖err z ρ‖)≤K₀*Real.exp (-(n:ℝ)) := by
    have b := (approx n M hn ε hε heps hs k z ρ line hρ hr rel).2 i j J
    have p := mul_le_mul_of_nonneg_left b (Real.exp_pos (η*s)).le
    rw [mul_pow] at p
    calc
      _ ≤ _ := p
      _ = K₀*(Real.exp (η*s)*(q^(2*n-4*(n/5)))^J) := by dsimp only [K₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (order n s hs') k0.le
  constructor
  · intro ρ hρ hr rel
    have b := num 0 ρ (Or.inr rfl) hρ hr rel 0 (by positivity)
    have kk : K₀≤K := by dsimp only [K]; have := inv_pos.mpr he; nlinarith only [mul_nonneg k0.le this.le]
    simpa using b.trans (mul_le_mul_of_nonneg_right kk (Real.exp_pos _).le)
  · intro x y hx ρ hρ hr rel
    let z := verticalPoint x y
    have b := num z ρ (Or.inl hx) hρ hr rel t htime
    have xl : η≤‖z‖ := hx ▸ (Complex.abs_re_le_norm z)
    have im : |y|≤‖z‖ := Complex.abs_im_le_norm z
    have yb : 1+y^2≤(1+‖z‖)^2 := by
      nlinarith only [sq_abs y,mul_le_mul im im (abs_nonneg _) (norm_nonneg z),norm_nonneg z]
    have yp : 0<1+y^2 := by positivity
    have eb : ‖Complex.exp (z*t)‖≤Real.exp (η*t) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right ((le_abs_self x).trans_eq hx) ht
    change ‖Complex.exp (z*t)*err z ρ/z‖≤_
    rw [norm_div,norm_mul,←div_eq_mul_inv]; apply (le_div_iff₀ yp).mpr
    have prod : ‖Complex.exp (z*t)‖*‖err z ρ‖*(1+y^2)≤K₀*Real.exp (-(n:ℝ)) := by
      calc
        _ ≤ Real.exp (η*t)*‖err z ρ‖*(1+‖z‖)^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right eb (norm_nonneg _)) yb yp.le (by positivity)
        _ = Real.exp (η*t)*((1+‖z‖)^2*‖err z ρ‖) := by ring
        _ ≤ _ := b
    rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (he.trans_le xl)).mpr
    have kk : K₀≤K*‖z‖ := by
      have l : K₀≤K*η := by dsimp only [K]; field_simp; linarith only [he]
      exact l.trans (mul_le_mul_of_nonneg_left xl kp.le)
    calc
      _ ≤ _ := prod
      _ ≤ (K*‖z‖)*Real.exp (-(n:ℝ)) := mul_le_mul_of_nonneg_right kk (Real.exp_pos _).le
      _ = _ := by ring

theorem ballistic_mirror_error {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E K : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (k : Face M) (i j : Fin (n+1)) (t : ℝ), 0≤t → t≤B*n →
    let d := slabBulkMass hν hε hs n M k
    let err := fun z ρ => (slabModePencil hν hε hs n M k z)⁻¹ i j-finiteMirrorGreen hν hε hs n M k z ρ i j J
    (∀ ρ,ρ≠0 → ‖ρ‖≤1 → bulkRelation d 0 ρ → ‖err 0 ρ‖≤K*Real.exp (-(n:ℝ))) ∧
    ∀ (x y : ℝ), |x|=η → ∀ ρ,ρ≠0 → ‖ρ‖≤1 → bulkRelation d (verticalPoint x y) ρ →
    ‖Complex.exp (verticalPoint x y*t)*err (verticalPoint x y) ρ/verticalPoint x y‖≤
      K*Real.exp (-(n:ℝ))*(1+y^2)⁻¹ := by
  obtain ⟨σ,sp,choose⟩ := ballistic_mirror_error_on_narrow_lines hν hb
  obtain ⟨E,K,data⟩ := choose σ sp le_rfl
  exact ⟨σ,E,K,sp,data⟩

/-- A pointwise integrable majorant controls the nonnegative Lebesgue integral.
No inverse transform or contour deformation is assumed here. -/
theorem vertical_absolute_error {a : ℝ} (ha : 0≤a) (f : ℝ → ℂ)
    (bound : ∀ y,‖f y‖≤a*(1+y^2)⁻¹) :
    (∫⁻ y : ℝ,ENNReal.ofReal ‖f y‖)≤ENNReal.ofReal (a*Real.pi) := by
  have nonneg : 0≤ᵐ[volume] (fun y : ℝ => a*(1+y^2)⁻¹) := Filter.Eventually.of_forall (fun _ => by positivity)
  have int := integrable_inv_one_add_sq.const_mul a
  calc
    _ ≤ ∫⁻ y : ℝ,ENNReal.ofReal (a*(1+y^2)⁻¹) := lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (bound y))
    _ = _ := by rw [←ofReal_integral_eq_lintegral_ofReal int nonneg,integral_const_mul,integral_univ_inv_one_add_sq]

end
end SlabHeat3D
