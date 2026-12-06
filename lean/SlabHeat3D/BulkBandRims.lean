import SlabHeat3D.BulkSlitRoot
namespace SlabHeat3D
open Complex Set Filter
open scoped Topology
noncomputable section

def upperRoot (θ : ℝ) : ℂ := ⟨Real.cos θ,Real.sin θ⟩
def lowerRoot (θ : ℝ) : ℂ := ⟨Real.cos θ,-Real.sin θ⟩

theorem rim_sum_product (θ : ℝ) :
    upperRoot θ+lowerRoot θ=2*(Real.cos θ:ℂ) ∧ upperRoot θ*lowerRoot θ=1 := by
  constructor <;> apply Complex.ext
  · change Real.cos θ+Real.cos θ=2*Real.cos θ-0*0; ring
  · change Real.sin θ+ -Real.sin θ=2*0+0*Real.cos θ; ring
  · change Real.cos θ*Real.cos θ-Real.sin θ*(-Real.sin θ)=1; nlinarith [Real.sin_sq_add_cos_sq θ]
  · change Real.cos θ*(-Real.sin θ)+Real.sin θ*Real.cos θ=0; ring

theorem rim_factorization {d y θ : ℝ} (disp : y^2=d+2-2*Real.cos θ)
    {z u : ℂ} (hu : u≠0) (rel : bulkRelation d z u) :
    (u-upperRoot θ)*(u-lowerRoot θ)=(z^2+(y:ℂ)^2)*u := by
  have cy : (y:ℂ)^2=(d:ℂ)+2-2*(Real.cos θ:ℂ) := by exact_mod_cast disp
  obtain ⟨a,b⟩ := rim_sum_product θ
  rw [cy]; linear_combination (bulk_polynomial hu rel)-u*a+b

/-- Damping selects opposite boundary values according to the sign of
Re(z) Im(z). The conclusion includes the real and imaginary axes whenever
an interior root exists. -/
theorem bulk_root_imaginary_sign {d : ℝ} {z u : ℂ} (hu : u≠0) (su : ‖u‖<1) (h : bulkRelation d z u) :
    (0≤z.re*z.im → u.im≤0) ∧ (z.re*z.im≤0 → 0≤u.im) := by
  have np := Complex.normSq_pos.mpr hu
  have ns : normSq u<1 := by rw [Complex.normSq_eq_norm_sq]; exact (sq_lt_one_iff₀ (norm_nonneg u)).mpr su
  have e := congrArg Complex.im h
  simp [Complex.inv_im,pow_two,Complex.mul_im] at e
  field_simp [np.ne'] at e
  constructor
  · intro p; by_contra! b
    nlinarith only [e,mul_pos b (sub_pos.mpr ns),mul_nonneg p np.le]
  · intro p; by_contra! b
    nlinarith only [e,mul_pos (neg_pos.mpr b) (sub_pos.mpr ns),mul_nonpos_of_nonpos_of_nonneg p np.le]

theorem bulk_rim_error {d y θ : ℝ} (disp : y^2=d+2-2*Real.cos θ)
    {z u : ℂ} (hu : u≠0) (su : ‖u‖<1) (rel : bulkRelation d z u) :
    (0≤z.re*z.im → ‖u-lowerRoot θ‖*Real.sin θ≤‖z^2+(y:ℂ)^2‖) ∧
    (z.re*z.im≤0 → ‖u-upperRoot θ‖*Real.sin θ≤‖z^2+(y:ℂ)^2‖) := by
  have e := congrArg norm (rim_factorization disp hu rel)
  simp only [norm_mul] at e
  have b := (mul_le_mul_of_nonneg_left su.le (norm_nonneg (z^2+(y:ℂ)^2)))
  rw [mul_one] at b
  obtain ⟨l,r⟩ := bulk_root_imaginary_sign hu su rel
  constructor
  · intro p
    have g : Real.sin θ≤‖u-upperRoot θ‖ := by
      have h := (abs_le.mp (Complex.abs_im_le_norm (u-upperRoot θ))).1
      change -‖u-upperRoot θ‖≤u.im-Real.sin θ at h; linarith only [l p,h]
    exact (mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans ((mul_comm _ _).le.trans (e.le.trans b))
  · intro p
    have g : Real.sin θ≤‖u-lowerRoot θ‖ := by
      have h := (Complex.im_le_norm (u-lowerRoot θ))
      change u.im- -Real.sin θ≤‖u-lowerRoot θ‖ at h; linarith only [r p,h]
    exact (mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans (e.le.trans b)

theorem vertical_imaginary_square (y : ℝ) : (verticalPoint 0 y)^2= -(y:ℂ)^2 := by
  apply Complex.ext <;> simp [pow_two,verticalPoint,Complex.mul_re,Complex.mul_im]

/-- Boundary values for arbitrary approaches in the two sign regions. On the
upper band these give the lower unit root from the right and upper from the
left; on the lower band the assignments interchange. -/
theorem bulk_band_limits {d y θ : ℝ} (hd : 0<d) (sine : 0<Real.sin θ) (disp : y^2=d+2-2*Real.cos θ) :
    Tendsto (contourSmallRoot d) (𝓝[{z : ℂ | z.re≠0 ∧ 0≤z.re*z.im}] (verticalPoint 0 y)) (𝓝 (lowerRoot θ)) ∧
    Tendsto (contourSmallRoot d) (𝓝[{z : ℂ | z.re≠0 ∧ z.re*z.im≤0}] (verticalPoint 0 y)) (𝓝 (upperRoot θ)) := by
  let p := verticalPoint 0 y
  have zero : p^2+(y:ℂ)^2=0 := by rw [vertical_imaginary_square,neg_add_cancel]
  have hz : Tendsto (fun z : ℂ => ‖z^2+(y:ℂ)^2‖) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun z : ℂ => ‖z^2+(y:ℂ)^2‖) := by fun_prop
    simpa only [zero,norm_zero] using (h.continuousAt (x:=p)).tendsto
  constructor <;> apply Metric.tendsto_nhds.mpr <;> intro ε ep
  all_goals
    have near := hz.eventually_lt_const (mul_pos ep sine)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds near] with z h b
    obtain ⟨nz,small,rel⟩ := contour_small_root_spec hd (z:=z) (Or.inl h.1)
    have bound := bulk_rim_error disp nz small rel
    rw [dist_eq_norm]
    first | exact lt_of_mul_lt_mul_right ((bound.1 h.2).trans_lt b) sine.le
          | exact lt_of_mul_lt_mul_right ((bound.2 h.2).trans_lt b) sine.le

/-- At either double root the distance is controlled by the square root of
the frequency defect, without division by sin θ. -/
theorem bulk_edge_distance {d y : ℝ} {τ : ℂ} (unit : τ^2=1) (edge : 2+(d:ℂ)-(y:ℂ)^2=2*τ)
    {z : ℂ} (rel : bulkRelation d z (contourSmallRoot d z)) (nz : contourSmallRoot d z≠0) (small : ‖contourSmallRoot d z‖≤1) :
    ‖contourSmallRoot d z-τ‖^2≤‖z^2+(y:ℂ)^2‖ := by
  let u := contourSmallRoot d z
  have e : (u-τ)^2=(z^2+(y:ℂ)^2)*u := by linear_combination (bulk_polynomial nz rel)+u*edge+unit
  rw [←norm_pow,e,norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left small (norm_nonneg (z^2+(y:ℂ)^2))

end
end SlabHeat3D
