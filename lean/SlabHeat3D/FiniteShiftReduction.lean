import SlabHeat3D.NativePolynomialNear
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R6 (52), reduction to fixed finite shifts. For fixed internal time
the two spatial polynomials work on every slab sequence. For each
sufficiently accurate face polynomial the size threshold may depend on
that polynomial. The same matrix occurs on both long legs. -/
theorem finite_shift_reduction {ν u η : ℝ} (p : 0<ν) (hu : 0≤u) (e : 0<η) :
    ∃ C D : SpatialPolynomial,
      (∀ x i j,‖lineSymbol ν u x i j-slabSymbol C.terms x i j‖≤η) ∧
      (∀ x i j,‖bareSymbol ν x i j-slabSymbol D.terms x i j‖≤η) ∧
      ∀ {ℓ : ℝ} (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (h : ∀ n,0≤ε n),
        Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
        Tendsto m atTop atTop → ∀ l q : ℝ,
        ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
          let U := hartreeEnergyRoot n (m n) p oneSpring (h n) hs
          ‖signedContraction (periodicTwoTime ν u) (nativeFace U (l*ε n^2/q))-
            signedContraction C.matrix
              (spatialRecord (n:=n) (M:=m n) D (slabQuantize (faceFejer ν ℓ l q j)))‖≤η := by
  let K := |spatialCost ν|+1
  have kp : 0<K := by unfold K; positivity
  let δ := min (min 1 η) (η/K)
  have d : 0<δ := by unfold δ; positivity
  have d' : δ≤1 := (min_le_left _ _).trans (min_le_left _ _)
  have de : δ≤η := (min_le_left _ _).trans (min_le_right _ _)
  have cost : spatialCost ν*δ≤η := by
    have k : spatialCost ν≤K :=
      (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_right k d.le).trans ((le_div_iff₀' kp).mp (min_le_right _ _))
  obtain ⟨C,D,c,b⟩ := spatial_inputs p u d
  refine ⟨C,D,fun x i j => (c x i j).trans de,fun x i j => (b x i j).trans de,?_⟩
  intro ℓ ε m inst h scale hm l q
  filter_upwards [native_polynomial_near p h scale hm l q d] with j hj
  filter_upwards [hj,physical_quantized_eventually p ℓ l q j m (by norm_num : (2:ℝ)<3)]
    with n hn a
  obtain ⟨hs,r⟩ := hn
  exact ⟨hs,(spatial_replacement p hu d d' C D c b _ _
    (native_face_bound p (h n) hs _) (matrix_pair_of_action a) r).trans cost⟩

end
end SlabHeat3D
