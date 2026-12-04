import SlabHeat3D.NativeHartreeEnergy
namespace SlabHeat3D
open Matrix Set
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- Compare two Green columns in time-reversed order. Friction cancels in
the mixed pairing. The endpoint term keeps the original inverse covariance. -/
theorem native_green_cross_comparison {ν g ε D : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v w : Field n M} (hv : ∀ i,0≤v i) (hw : ∀ i,0≤w i) (hD : 0≤D) (gap : ∀ i,|3*ε*(v i-w i)|≤D)
    {i j : I} {x y : ℝ → Phase n M} (hx : IsNativeGreenPath (hartreeMatrix ν g ε v) i x)
    (hy : IsNativeGreenPath (hartreeMatrix ν g ε w) j y) {T : ℝ} (hT : 0≤T) :
    |(x T).1 j-(y T).1 i|≤D/ν^4+(D/ν^3)*T := by
  let K := hartreeMatrix ν g ε v
  let L := hartreeMatrix ν g ε w
  let F := fun s => (x s).1 ⬝ᵥ (L *ᵥ (y (T-s)).1)-(x s).2 ⬝ᵥ (y (T-s)).2
  let d := fun s => (y (T-s)).2 ⬝ᵥ ((K-L) *ᵥ (x s).1)
  have derivF (s : ℝ) : HasDerivAt F (d s) s := by
    let q := (x s).1
    let p := (x s).2
    let r := (y (T-s)).1
    let a := (y (T-s)).2
    have ht : HasDerivAt (fun t : ℝ => T-t) (-1) s := by simpa using (hasDerivAt_id' s).const_sub T
    have qr : HasDerivAt (fun t => (y t).1) a (T-s) := (hy.deriv _).fst
    have pr : HasDerivAt (fun t => (y t).2) (fun k => -(L *ᵥ r) k-friction k*a k) (T-s) := (hy.deriv _).snd
    have ar : HasDerivAt (fun t => (y (T-t)).1) (-a) s := by
      simpa [Function.comp_def,a] using (qr.scomp s ht)
    have ap : HasDerivAt (fun t => (y (T-t)).2) (-(fun k => -(L *ᵥ r) k-friction k*a k)) s := by
      simpa [Function.comp_def,r,a,L] using (pr.scomp s ht)
    have b := (field_dot_derivative (hx.deriv s).fst (field_matrix_derivative L ar)).sub (field_dot_derivative (hx.deriv s).snd ap)
    convert b using 1
    change a ⬝ᵥ ((K-L) *ᵥ q)=p ⬝ᵥ (L *ᵥ r)+q ⬝ᵥ (L *ᵥ -a)-
      ((fun k => -(K *ᵥ q) k-friction k*p k) ⬝ᵥ a+p ⬝ᵥ -(fun k => -(L *ᵥ r) k-friction k*a k))
    rw [sub_mulVec,dotProduct_sub,mulVec_neg,dotProduct_neg,open_hartree_pair_symmetric ν g ε w q a]
    unfold dotProduct
    simp only [←Finset.sum_neg_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Pi.neg_apply]
    apply Finset.sum_congr rfl; intro k _; ring
  have bound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖d s‖≤D/ν^3 := by
    rw [Real.norm_eq_abs]
    apply (abs_leg_dot_le _ _).trans
    have b := (hartree_stiffness_difference_length (ν:=ν) (g:=g) hD gap (x s).1).trans (mul_le_mul_of_nonneg_left (native_green_energy hν hg hε hv hx hs.1).1 hD)
    apply (mul_le_mul (native_green_energy hν hg hε hw hy (sub_nonneg.mpr hs.2.le)).2 b (Real.sqrt_nonneg _) (by positivity)).trans_eq
    ring
  have osc := norm_image_sub_le_of_norm_deriv_le_segment' (fun s (_ : s∈Icc 0 T) => (derivF s).hasDerivWithinAt) bound T (right_mem_Icc.mpr hT)
  rw [Real.norm_eq_abs,sub_zero] at osc
  have FT : F T=(x T).1 j := by
    dsimp only [F]; rw [sub_self,hy.initial]
    change (x T).1 ⬝ᵥ (L *ᵥ L⁻¹.col j)-(x T).2 ⬝ᵥ 0=_
    rw [show L *ᵥ L⁻¹.col j=Pi.single j 1 from green_column_solve (physical_hartree_posDef hν hg hε hw) j,dotProduct_single_one,dotProduct_zero,sub_zero]
  have F0 : F 0-(y T).1 i=(y T).1 ⬝ᵥ ((L-K) *ᵥ K⁻¹.col i) := by
    dsimp only [F]; rw [sub_zero,hx.initial]
    change K⁻¹.col i ⬝ᵥ (L *ᵥ (y T).1)-(0:Field n M) ⬝ᵥ (y T).2-_=_
    rw [zero_dotProduct,sub_zero,open_hartree_pair_symmetric ν g ε w,sub_mulVec,dotProduct_sub,
      show K *ᵥ K⁻¹.col i=Pi.single i 1 from green_column_solve (physical_hartree_posDef hν hg hε hv) i,dotProduct_single_one]
  have rev (a : I) : |3*ε*(w a-v a)|≤D := by rw [abs_mul,abs_sub_comm,←abs_mul]; exact gap a
  have initial : legLength (K⁻¹.col i)≤1/ν^2 := by
    have b := (native_green_energy hν hg hε hv hx (le_refl (0:ℝ))).1
    rw [hx.initial] at b; exact b
  have initErr : |F 0-(y T).1 i|≤D/ν^4 := by
    rw [F0]; apply (abs_leg_dot_le _ _).trans
    have b := (hartree_stiffness_difference_length (ν:=ν) (g:=g) hD rev (K⁻¹.col i)).trans (mul_le_mul_of_nonneg_left initial hD)
    apply (mul_le_mul (native_green_energy hν hg hε hw hy hT).1 b (Real.sqrt_nonneg _) (by positivity)).trans_eq
    ring
  rw [←FT]
  exact (abs_sub_le (F T) (F 0) ((y T).1 i)).trans ((add_le_add osc initErr).trans_eq (add_comm _ _))

/-- Native position covariance is reciprocal despite the face friction. -/
theorem native_green_reciprocity {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) {i j : I} {x y : ℝ → Phase n M}
    (hx : IsNativeGreenPath (hartreeMatrix ν g ε v) i x) (hy : IsNativeGreenPath (hartreeMatrix ν g ε v) j y)
    {T : ℝ} (hT : 0≤T) : (x T).1 j=(y T).1 i := by
  have b := native_green_cross_comparison hν hg hε hv hv (le_refl (0:ℝ)) (fun k => by simp) hx hy hT
  exact sub_eq_zero.mp (by simpa using b)

end
end SlabHeat3D
