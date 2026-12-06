import SlabHeat3D.HartreeCutoffCovariance
import SlabHeat3D.NativePositionCovariance
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

def nativeWaveGenerator (K : Matrix I I ℝ) : Phase n M →ₗ[ℝ] Phase n M where
  toFun x := (x.2,fun i => -(K *ᵥ x.1) i-friction i*x.2 i)
  map_add' x y := by ext i <;> simp [mulVec_add]; ring
  map_smul' r x := by ext i <;> simp [mulVec_smul]; ring

def nativeGreenPath (K : Matrix I I ℝ) (i : I) (t : ℝ) : Phase n M :=
  NormedSpace.exp (t • (nativeWaveGenerator K).toContinuousLinearMap) (K⁻¹.col i,0)

structure IsNativeGreenPath (K : Matrix I I ℝ) (i : I) (x : ℝ → Phase n M) : Prop where
  initial : x 0=(K⁻¹.col i,0)
  deriv (t : ℝ) : HasDerivAt x ((x t).2,fun j => -(K *ᵥ (x t).1) j-friction j*(x t).2 j) t

theorem native_green_path_solves (K : Matrix I I ℝ) (i : I) : IsNativeGreenPath K i (nativeGreenPath K i) := by
  constructor
  · simp [nativeGreenPath]
  · intro t
    simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
      (hasDerivAt_exp_smul_const' (nativeWaveGenerator K).toContinuousLinearMap t).clm_apply (hasDerivAt_const t (K⁻¹.col i,(0:Field n M)))

theorem physical_green_path_solves {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) (i : I) :
    let K := physicalHartree n M hν hg hε hs
    let U := hartreeEnergyRoot n M hν hg hε hs
    IsNativeGreenPath K i (fun t => hartreeState U U⁻¹ t (K⁻¹.col i,0)) :=
  ⟨physical_hartree_state_initial hν hg hε hs _,physical_hartree_state_derivative hν hg hε hs _⟩

theorem field_dot_derivative {u v : ℝ → Field n M} {z w : Field n M} {t : ℝ}
    (h : HasDerivAt u z t) (k : HasDerivAt v w t) :
    HasDerivAt (fun s => u s ⬝ᵥ v s) (z ⬝ᵥ v t+u t ⬝ᵥ w) t := by
  have e := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => ((hasDerivAt_pi.mp h j).mul (hasDerivAt_pi.mp k j)))
  simpa only [dotProduct,Finset.sum_add_distrib] using e

theorem field_matrix_derivative (K : Matrix I I ℝ) {u : ℝ → Field n M} {z : Field n M} {t : ℝ}
    (h : HasDerivAt u z t) : HasDerivAt (fun s => K *ᵥ u s) (K *ᵥ z) t :=
  K.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem open_hartree_pair_symmetric (ν g ε : ℝ) (v a b : Field n M) :
    a ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ b)=b ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ a) := by
  rw [hartree_bilinear,hartree_bilinear,dotProduct_comm (slabIncidence *ᵥ a)]
  congr 1; apply Finset.sum_congr rfl; intro j _; ring

/-- Size-independent mechanical energy bound for any native Green column with actual face damping. -/
theorem native_green_energy {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) {v : Field n M}
    (hv : ∀ i,0≤v i) {i : I} {x : ℝ → Phase n M} (hx : IsNativeGreenPath (hartreeMatrix ν g ε v) i x)
    {t : ℝ} (ht : 0≤t) :
    legLength (x t).1≤1/ν^2 ∧ legLength (x t).2≤1/ν := by
  let K := hartreeMatrix ν g ε v
  let E := fun s => (x s).1 ⬝ᵥ (K *ᵥ (x s).1)+(x s).2 ⬝ᵥ (x s).2
  have ed (s : ℝ) : HasDerivAt E (-(2*∑ j,friction j*(x s).2 j^2)) s := by
    let p := (x s).2
    let q := (x s).1
    let a := fun j => -(K *ᵥ q) j-friction j*p j
    have hq : HasDerivAt (fun r => (x r).1) p s := (hx.deriv s).fst
    have hp : HasDerivAt (fun r => (x r).2) a s := (hx.deriv s).snd
    have b := (field_dot_derivative hq (field_matrix_derivative K hq)).add (field_dot_derivative hp hp)
    convert b using 1
    change _=p ⬝ᵥ (K *ᵥ q)+q ⬝ᵥ (K *ᵥ p)+(a ⬝ᵥ p+p ⬝ᵥ a)
    rw [open_hartree_pair_symmetric ν g ε v q p,dotProduct_comm a p]
    dsimp only [a]; unfold dotProduct; simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _; dsimp only [p]; ring
  have anti := antitone_of_deriv_nonpos (fun s => (ed s).differentiableAt) (fun s => (ed s).deriv.le.trans (by
    apply neg_nonpos.mpr; apply mul_nonneg (by norm_num); apply Finset.sum_nonneg; intro j _; apply mul_nonneg _ (sq_nonneg _); unfold friction; split_ifs <;> norm_num))
  have b := anti ht
  have e0 : E 0=K⁻¹ i i := by
    dsimp only [E]; rw [hx.initial]; change K⁻¹.col i ⬝ᵥ (K *ᵥ K⁻¹.col i)+(0:Field n M) ⬝ᵥ 0=_
    rw [show K *ᵥ K⁻¹.col i=Pi.single i 1 from green_column_solve (physical_hartree_posDef hν hg hε hv) i,dotProduct_single_one,zero_dotProduct,add_zero]; rfl
  rw [e0] at b
  have bm : E t≤1/ν^2 := b.trans (physical_hartree_column_bounds hν hg hε hv i).2.1
  have m : (x t).2 ⬝ᵥ (x t).2=legMass (x t).2 := by simp only [dotProduct,legMass,sq]
  have est : ν^2*legLength (x t).1^2+legLength (x t).2^2≤1/ν^2 := by
    rw [leg_length_sq,leg_length_sq]; exact (add_le_add (physical_hartree_coercive (ν:=ν) hg hε hv (x t).1) (le_refl (legMass (x t).2))).trans (by simpa only [E,m] using bm)
  constructor
  · apply le_of_not_gt; intro bad
    have h : 1<ν^2*legLength (x t).1 := by simpa only [mul_comm (ν^2)] using (div_lt_iff₀ (sq_pos_of_pos hν)).mp bad
    have b' := (le_div_iff₀ (sq_pos_of_pos hν)).mp est
    nlinarith only [b',mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) h,mul_nonneg (sq_nonneg ν) (sq_nonneg (legLength (x t).2))]
  · apply le_of_not_gt; intro bad
    have h : 1<legLength (x t).2*ν := (div_lt_iff₀ hν).mp bad
    nlinarith only [(le_div_iff₀ (sq_pos_of_pos hν)).mp est,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) h,mul_nonneg (sq_nonneg (ν^2)) (sq_nonneg (legLength (x t).1))]

end
end SlabHeat3D
