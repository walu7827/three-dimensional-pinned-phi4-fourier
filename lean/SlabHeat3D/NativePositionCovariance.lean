import SlabHeat3D.PositionReturnKernel
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def oneStateFlow (U : Matrix I I ℝ) (t : ℝ) :=
  NormedSpace.exp (t • (energyDriftMatrix U).mulVecLin.toContinuousLinearMap)

theorem one_state_flow_derivative (U : Matrix I I ℝ) (v : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s => oneStateFlow U s v) (energyDriftMatrix U *ᵥ oneStateFlow U t v) t := by
  simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
    (hasDerivAt_exp_smul_const' (energyDriftMatrix U).mulVecLin.toContinuousLinearMap t).clm_apply (hasDerivAt_const t v)

theorem coefficient_state_flow_duality (U : Matrix I I ℝ) (z w : J → ℝ) (T : ℝ) :
    oneCoefficientFlow U T z ⬝ᵥ w=z ⬝ᵥ oneStateFlow U T w := by
  let u := fun s : ℝ => oneCoefficientFlow U (T-s) z
  let v := fun s : ℝ => oneStateFlow U s w
  let B := energyDriftMatrix U
  let f := fun s => u s ⬝ᵥ v s
  have h (s : ℝ) : HasDerivAt f 0 s := by
    have st : HasDerivAt (fun r : ℝ => T-r) (-1) s := by simpa using (hasDerivAt_id' s).const_sub T
    have hd := (one_coefficient_flow_derivative U z (T-s)).scomp s st
    have a (j : J) : HasDerivAt (fun r => u r j) (-((Bᵀ *ᵥ u s) j)) s := by
      simpa [u,B,Function.comp_def] using (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).hasFDerivAt.comp_hasDerivAt s hd
    have b (j : J) : HasDerivAt (fun r => v r j) ((B *ᵥ v s) j) s :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).hasFDerivAt.comp_hasDerivAt s (one_state_flow_derivative U w s)
    have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (a j).mul (b j))
    convert H using 1
    simp only [neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    change 0= -((Bᵀ *ᵥ u s) ⬝ᵥ v s)+(u s ⬝ᵥ (B *ᵥ v s))
    rw [dotProduct_mulVec,←mulVec_transpose,neg_add_cancel]
  have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) 0 T
  simpa [f,u,v,oneCoefficientFlow,oneStateFlow] using e

/-- Harmonic state propagator in the original (q,p) variables. -/
def hartreeState (U A : Matrix I I ℝ) (t : ℝ) (x : Phase n M) : Phase n M :=
  let y := oneStateFlow U t (energyChart U x)
  (A *ᵥ (fun i => y (.inl i)),fun i => y (.inr i))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "H₀" => physicalHartree n M hν hg hε hs
local notation "a₀" => energyPositionRow U⁻¹

theorem physical_hartree_state_initial (x : Phase n M) : hartreeState U U⁻¹ 0 x=x := by
  simp [hartreeState,oneStateFlow,energyChart,mulVec_mulVec,(physical_energy_root_inverse hν hg hε hs).1]

/-- In native coordinates the paths solve q'=p and p'=-H*q-Γp,
with the same two finite-slab faces. -/
theorem physical_hartree_state_derivative (x : Phase n M) (t : ℝ) :
    let f := fun s => hartreeState U U⁻¹ s x
    HasDerivAt f ((f t).2,fun i => -(H₀ *ᵥ (f t).1) i-friction i*(f t).2 i) t := by
  let y := fun s => oneStateFlow U s (energyChart U x)
  have hd := one_state_flow_derivative U (energyChart U x) t
  have coord (j : J) : HasDerivAt (fun s => y s j) (energyLinearDrift U (y t) j) t := by
    rw [←energy_drift_matrix_action]
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  let p := fun i : I => y t (.inr i)
  let r := fun i : I => y t (.inl i)
  have qd (i : I) : HasDerivAt (fun s => (U⁻¹ *ᵥ (fun j => y s (.inl j))) i) (p i) t := by
    have e := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (coord (.inl j)).const_mul (U⁻¹ i j))
    change HasDerivAt _ ((U⁻¹ *ᵥ (U *ᵥ p)) i) _ at e
    rwa [mulVec_mulVec,(physical_energy_root_inverse hν hg hε hs).1,one_mulVec] at e
  have pd (i : I) : HasDerivAt (fun s => y s (.inr i)) (-(H₀ *ᵥ (U⁻¹ *ᵥ r)) i-friction i*p i) t := by
    have mat : H₀*U⁻¹=U := by
      rw [←physical_energy_root_square hν hg hε hs,Matrix.mul_assoc,(physical_energy_root_inverse hν hg hε hs).2.1,Matrix.mul_one]
    rw [mulVec_mulVec,mat]; exact coord (.inr i)
  exact (hasDerivAt_pi.mpr qd).prodMk (hasDerivAt_pi.mpr pd)

private theorem column_chart (i : I) : energyChart U (H₀⁻¹.col i,(0:Field n M))=a₀ i := by
  have solve : H₀ *ᵥ H₀⁻¹.col i=Pi.single i 1 :=
    physical_hartree_column_solve hν hg hε (fun j => ((physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs).1 j).1.le) i
  have lift : U *ᵥ H₀⁻¹.col i=U⁻¹ *ᵥ Pi.single i 1 := by
    rw [←solve,mulVec_mulVec,←physical_energy_root_square hν hg hε hs,←Matrix.mul_assoc,
      (physical_energy_root_inverse hν hg hε hs).1,Matrix.one_mul]
  funext j; cases j with
  | inr k => rfl
  | inl k =>
    change (U *ᵥ H₀⁻¹.col i) k=U⁻¹ i k
    rw [lift,mulVec_single_one]
    exact congrArg (fun A : Matrix I I ℝ => A i k) (physical_energy_root_inverse hν hg hε hs).2.2

/-- The ordering is output j, source i. This is the (j,i) entry of the
native qq propagator multiplied by the inverse Hartree stiffness. -/
theorem physical_native_position_covariance (i j : I) (t : ℝ) :
    positionReading U U⁻¹ t i j=(hartreeState U U⁻¹ t (H₀⁻¹.col i,0)).1 j := by
  unfold positionReading; rw [dotProduct_comm,coefficient_state_flow_duality]
  unfold hartreeState; rw [column_chart hν hg hε hs]
  simp only [energyPositionRow,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,add_zero,mulVec]

theorem physical_position_covariance_initial (i j : I) :
    positionReading U U⁻¹ 0 i j=H₀⁻¹ j i := by
  rw [physical_native_position_covariance hν hg hε hs,physical_hartree_state_initial hν hg hε hs]; rfl

end
end SlabHeat3D
