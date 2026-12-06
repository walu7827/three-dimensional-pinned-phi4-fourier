import SlabHeat3D.FiniteMirrorHolomorphy
import SlabHeat3D.CausalFourierLaplace
namespace SlabHeat3D
open Complex Filter Finset MeasureTheory Set
open scoped Topology BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Both ends of the frequency axis, uniformly over the real coordinate. -/
def highImaginary : Filter ℂ := comap (fun z : ℂ => |z.im|) atTop

theorem eventually_off_bands_high (d : ℝ) : ∀ᶠ z in highImaginary,z∈offBulkBands d := by
  have h : Tendsto (fun z : ℂ => |z.im|) highImaginary atTop := tendsto_comap
  filter_upwards [h.eventually (eventually_gt_atTop (|d|+5))] with z hz
  exact Or.inr (Or.inr (by nlinarith only [hz,le_abs_self d,abs_nonneg d,sq_abs z.im]))

/-- Control both the decaying root and the boundary friction times the root. -/
theorem high_bulk_root {d : ℝ} (hd : 0<d) :
    Tendsto (contourSmallRoot d) highImaginary (𝓝 0) ∧
    Tendsto (fun z => (1-z)*contourSmallRoot d z) highImaginary (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => 1+‖z‖) highImaginary atTop :=
    tendsto_atTop_mono (fun z => (Complex.abs_im_le_norm z).trans (by linarith)) tendsto_comap
  have b : ∀ᶠ z in highImaginary,(1+‖z‖)*‖contourSmallRoot d z‖≤2*(5+d)/(1+‖z‖) := by
    filter_upwards [eventually_off_bands_high d] with z off
    obtain ⟨nz,sm,rel⟩ := off_bands_root_spec hd off
    rw [le_div_iff₀ (by positivity)]
    rw [show (1+‖z‖)*‖contourSmallRoot d z‖*(1+‖z‖)=(1+‖z‖)^2*‖contourSmallRoot d z‖ by ring]
    exact weighted_root_frequency hd.le le_rfl nz sm.le rel
  have close (f : ℂ → ℂ) (hf : ∀ z,‖f z‖≤(1+‖z‖)*‖contourSmallRoot d z‖) :
      Tendsto f highImaginary (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr; intro ε ep
    filter_upwards [b,(h.const_div_atTop (2*(5+d))).eventually_lt_const ep] with z bz low
    rw [dist_zero_right]; exact (hf z).trans_lt (bz.trans_lt low)
  refine ⟨close _ (fun z => le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg z])),close _ ?_⟩
  intro z; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using norm_sub_le (1:ℂ) z) (norm_nonneg _)

/-- Scaling before taking the limit keeps the ghost-site contribution
in the first recurrence and the two-step term in each later recurrence. -/
theorem high_scaled_transfer {n : ℕ} {ρ b : ℂ → ℂ} {a : ℂ → ℕ → ℂ}
    (hr : Tendsto ρ highImaginary (𝓝 0))
    (hb : Tendsto (fun z => b z*ρ z) highImaginary (𝓝 0))
    (ha : ∀ j,j≤n → Tendsto (fun z => ρ z*a z j) highImaginary (𝓝 1)) :
    ∀ j,j≤n+1 → Tendsto (fun z => scaledTransfer (ρ z) (leftTransfer (a z) (b z)) j) highImaginary (𝓝 1)
  | 0,_ => by simp [scaledTransfer,leftTransfer]; exact tendsto_const_nhds
  | 1,_ => by
    have e := (ha 0 (Nat.zero_le _)).sub hb
    rw [sub_zero] at e
    exact e.congr' (Eventually.of_forall (fun z => by simp [scaledTransfer,leftTransfer]; ring))
  | j+2,hj => by
    have e := ((ha (j+1) (by omega)).mul (high_scaled_transfer hr hb ha (j+1) (by omega))).sub
      ((hr.pow 2).mul (high_scaled_transfer hr hb ha j (by omega)))
    simp only [one_mul,zero_pow (by decide : 2≠0),zero_mul,sub_zero] at e
    apply e.congr'; apply Eventually.of_forall; intro z
    simp only [scaledTransfer,leftTransfer,pow_succ]
    ring

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)

theorem high_slab_transfer (k : Face M) (hd : 0<slabBulkMass hν hε hs n M k) :
    let ρ := contourSmallRoot (slabBulkMass hν hε hs n M k)
    ∀ j,j≤n+1 → Tendsto (fun z => scaledTransfer (ρ z) (slabTransfer hν hε hs n M k z) j) highImaginary (𝓝 1) := by
  intro ρ
  obtain ⟨hr,hb⟩ := high_bulk_root hd
  apply high_scaled_transfer hr hb
  intro j hj
  let v := cutoffLayers n M hν hg hε hs (n/5)
  let c := periodicHartreeValue hν hg hε n M hs
  let V := layerContrast ε c v j
  have e := ((hr.pow 2).add (tendsto_const_nhds (x:=(1:ℂ)))).add (hr.mul_const V)
  simp only [zero_pow (by decide : 2≠0),zero_add,zero_mul,add_zero] at e
  apply e.congr'
  filter_upwards [eventually_off_bands_high (slabBulkMass hν hε hs n M k)] with z off
  obtain ⟨nz,_,rel⟩ := off_bands_root_spec hd off
  have eq : normalCoefficient ν ε v k z j-(ρ z+(ρ z)⁻¹)=V :=
    bulk_coefficient_difference ν ε c v k z (ρ z) rel hj
  change (ρ z)^2+1+ρ z*V=ρ z*normalCoefficient ν ε v k z j
  have ne : ρ z≠0 := nz
  rw [←eq]; field_simp; ring

theorem scaled_face_pair {ρ : ℂ} (nz : ρ≠0) (u : ℕ → ℂ) (R : ℕ) :
    reflectionA ρ u (R+1)=scaledTransfer ρ u (R+1)-ρ^2*scaledTransfer ρ u R ∧
    ρ^(2*R)*reflectionB ρ u (R+1)=scaledTransfer ρ u R-scaledTransfer ρ u (R+1) := by
  unfold reflectionA reflectionB scaledTransfer
  rw [mul_comm 2 R,pow_mul,pow_succ,pow_succ,inv_pow]
  constructor
  · ring
  · field_simp; ring

theorem high_slab_faces (k : Face M) (hd : 0<slabBulkMass hν hε hs n M k) :
    let ρ := contourSmallRoot (slabBulkMass hν hε hs n M k)
    Tendsto (fun z => slabFaceA hν hε hs n M k z (ρ z)) highImaginary (𝓝 1) ∧
    Tendsto (fun z => slabRoundTrip hν hε hs n M k z (ρ z)) highImaginary (𝓝 0) := by
  intro ρ
  let R := n/5
  let A := fun z => slabFaceA hν hε hs n M k z (ρ z)
  let B := fun z => slabFaceB hν hε hs n M k z (ρ z)
  have hr := (high_bulk_root hd).1
  have a := high_slab_transfer hν hε hs k hd R (by dsimp only [R]; omega)
  have b := high_slab_transfer hν hε hs k hd (R+1) (by dsimp only [R]; omega)
  have first : Tendsto A highImaginary (𝓝 1) := by
    have e := b.sub ((hr.pow 2).mul a)
    norm_num at e
    apply e.congr'
    filter_upwards [eventually_off_bands_high (slabBulkMass hν hε hs n M k)] with z off
    exact (scaled_face_pair (off_bands_root_spec hd off).1 (slabTransfer hν hε hs n M k z) R).1.symm
  have second : Tendsto (fun z => ρ z^(2*R)*B z) highImaginary (𝓝 0) := by
    have e := a.sub b
    rw [sub_self] at e
    apply e.congr'
    filter_upwards [eventually_off_bands_high (slabBulkMass hν hε hs n M k)] with z off
    exact (scaled_face_pair (off_bands_root_spec hd off).1 (slabTransfer hν hε hs n M k z) R).2.symm
  refine ⟨first,?_⟩
  have e := ((second.div first one_ne_zero).pow 2).mul (hr.pow (2*n-4*R))
  simp only [zero_div,zero_pow (by decide : 2≠0),zero_mul] at e
  apply e.congr'; apply Eventually.of_forall; intro z
  change (ρ z^(2*R)*B z/A z)^2*ρ z^(2*n-4*R)=(B z/A z)^2*ρ z^(2*n)
  rw [show ρ z^(2*n)=(ρ z^(2*R))^2*ρ z^(2*n-4*R) by
    rw [←pow_mul,←pow_add]; congr 1; dsimp only [R]; omega]
  ring

/-- Fixed-size limit, uniform in the real coordinate. The round-trip sum
has a finite limit even without a bound on the unscaled reflected coefficient. -/
theorem high_finite_mode (k : Face M) (hd : 0<slabBulkMass hν hε hs n M k)
    (i j : Fin (n+1)) (J : ℕ) :
    Tendsto (finiteModeValue hν hε hs k i j J) highImaginary (𝓝 0) := by
  let l := min i.val j.val
  let r := max i.val j.val
  have hl : l≤n := (min_le_left ..).trans (Nat.le_of_lt_succ i.isLt)
  have hr := (high_bulk_root hd).1
  have w := high_slab_transfer hν hε hs k hd
  obtain ⟨a,q⟩ := high_slab_faces hν hε hs k hd
  have num := (hr.mul (tendsto_const_nhds (x:=(1:ℂ)) |>.sub (hr.pow 2))).mul
    (((hr.pow (r-l)).mul (w l (by omega))).mul (w (n-r) (by omega)))
  have den := (a.pow 2)
  have geom := tendsto_finset_sum (range J) (fun p _ => q.pow p)
  have e := (num.div den (by norm_num)).mul geom
  simp only [zero_mul,zero_div] at e
  exact e

/-- At fixed physical parameters the two horizontal sides can be removed.
The estimate includes every subinterval in either orientation. Continuity
at large height ensures that the interval integrals are genuine. -/
theorem physical_horizontal_edges (k : Face M) (i j : Fin (n+1)) (J : ℕ)
    {η t : ℝ} (hp : 0<η) (ht : 0≤t) :
    let G := finiteModeValue hν hε hs k i j J
    let f := fun (y x : ℝ) => -Complex.exp (verticalPoint x y*t)*G (verticalPoint x y)/verticalPoint x y
    ∀ δ : ℝ,0<δ → ∃ Y : ℝ,∀ y : ℝ,Y≤|y| → ∀ a b : ℝ,a∈Icc (-η) η → b∈Icc (-η) η →
      IntervalIntegrable (f y) volume a b ∧ ‖∫ x in a..b,f y x‖<δ := by
  intro G f δ dp
  let d := slabBulkMass hν hε hs n M k
  have hd : 0<d := (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε le_rfl hs k).1
  have g := high_finite_mode hν hε hs k hd i j J
  have face := (high_slab_faces hν hε hs k hd).1
  let A := Real.exp (η*t)
  have ap : 0<A := Real.exp_pos _
  let u := δ/(4*η*A)
  have up : 0<u := div_pos dp (by positivity)
  have H : ∀ᶠ z in highImaginary,DifferentiableAt ℂ G z ∧ ‖G z‖<u := by
    filter_upwards [eventually_off_bands_high d,face.eventually_ne one_ne_zero,
      Metric.tendsto_nhds.mp g u up] with z off nz small
    exact ⟨differentiableAt_finite_mirror hν hε hs k i j J off nz,by simpa using small⟩
  obtain ⟨Y,high⟩ := eventually_atTop.mp (eventually_comap.mp H)
  refine ⟨max Y 1,?_⟩
  intro y hy a b ha hb
  have inside : uIcc a b ⊆ Icc (-η) η := uIcc_subset_Icc ha hb
  have size (x : ℝ) : 1≤‖verticalPoint x y‖ :=
    ((le_max_right ..).trans hy).trans (Complex.abs_im_le_norm (verticalPoint x y))
  have hz (x : ℝ) : verticalPoint x y≠0 := norm_pos_iff.mp (zero_lt_one.trans_le (size x))
  have c : Continuous (fun x => verticalPoint x y) := by
    simp_rw [vertical_point_parts]; fun_prop
  have h (x : ℝ) := high |y| ((le_max_left ..).trans hy) (verticalPoint x y) rfl
  have cf : Continuous (fun x => f y x) := by
    apply continuous_iff_continuousAt.mpr; intro x
    have cx : ContinuousAt (fun v => verticalPoint v y) x := c.continuousAt
    have cg : ContinuousAt (fun v => G (verticalPoint v y)) x :=
      (h x).1.continuousAt.comp (f:=fun v => verticalPoint v y) cx
    exact (((cx.mul continuousAt_const).cexp.neg.mul cg).div cx (hz x))
  refine ⟨cf.intervalIntegrable a b,?_⟩
  have bnd : ‖∫ x in a..b,f y x‖≤A*u*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have le := (inside (uIoc_subset_uIcc hx)).2
    have tilt : ‖-Complex.exp (verticalPoint x y*t)‖≤A := by
      simp only [norm_neg,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le ht)
    dsimp only [f]; rw [norm_div,norm_mul]
    exact (div_le_self (by positivity) (size x)).trans
      (mul_le_mul tilt (h x).2.le (norm_nonneg _) ap.le)
  have length : |b-a|≤2*η := abs_le.mpr ⟨by linarith [ha.2,hb.1],by linarith [ha.1,hb.2]⟩
  apply (bnd.trans (mul_le_mul_of_nonneg_left length (mul_pos ap up).le)).trans_lt
  rw [show A*u*(2*η)=δ/2 by dsimp only [u]; field_simp; norm_num]
  exact half_lt_self dp

end
end SlabHeat3D
