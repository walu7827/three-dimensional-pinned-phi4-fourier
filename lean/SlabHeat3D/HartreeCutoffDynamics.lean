import SlabHeat3D.NativeWaveComparison
import SlabHeat3D.HartreeMirror
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section

def cutoffPositionReading (n M : ℕ) [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) (t : ℝ) (i j : Site n M) :=
  let v := hartreeProfile n M hν hg hε hs
  let c := periodicHartreeValue hν hg hε n M hs
  (nativeGreenPath (hartreeMatrix ν g ε (cutoffProfile R v c)) i t).1 j

/-- Exact same input/output ordering as the force-return covariance. The
cut path starts from its own inverse, with the original free ends and friction. -/
theorem physical_cutoff_dynamics {ν g e : ℝ} (hν : 0<ν) (hg : 0≤g) (hs : 3*e<ν^4) :
    ∃ α : ℝ,0<α ∧ ∃ C : ℝ,0≤C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (he : ε≤e)
      (R : ℕ) (t : ℝ) (_ : 0≤t) (i j : Site n M),
      let small : 3*ε<ν^4 := lt_of_le_of_lt (by linarith) hs
      let U := hartreeEnergyRoot n M hν hg hε small
      |positionReading U U⁻¹ t i j-cutoffPositionReading n M hν hg hε small R t i j|≤
        C*ε*Real.exp (-α*(R:ℝ))*(1/ν^4+t/ν^3) := by
  obtain ⟨α,ha,C,hC,bc⟩ := physical_hartree_boundary_layer hν hg hs
  refine ⟨α,ha,C,hC,?_⟩; intro n M inst ε hε he R t ht i j small U
  let v := hartreeProfile n M hν hg hε small
  let c := periodicHartreeValue hν hg hε n M small
  let w := cutoffProfile R v c
  let L := hartreeMatrix ν g ε w
  let D := C*ε*Real.exp (-α*(R:ℝ))
  have hv (k : Site n M) : 0≤v k := ((physical_hartree_self_consistent hν hg hε small).1 k).1.le
  have hw : ∀ k,0≤w k := cutoff_profile_nonneg hv (physical_periodic_hartree_value hν hg hε n M small).1.le R
  have hD : 0≤D := mul_nonneg (mul_nonneg hC hε) (Real.exp_pos _).le
  have b := native_green_cross_comparison hν hg hε hv hw hD
    (cutoff_mass_gap ha.le (mul_nonneg hC hε) (bc n M ε hε he) R)
    (physical_green_path_solves hν hg hε small i) (native_green_path_solves L j) ht
  have eq := native_green_reciprocity hν hg hε hw (native_green_path_solves L j) (native_green_path_solves L i) ht
  rw [physical_native_position_covariance]
  change |_-(nativeGreenPath L i t).1 j|≤_
  rw [←eq]; apply b.trans_eq; dsimp only [D]; ring

/-- At the prescribed R=floor(n/5), exponential localization absorbs two time powers
uniformly throughout the ballistic window. Includes n<5. -/
theorem cutoff_exponential_window {α B : ℝ} (ha : 0<α) (hb : 0≤B) :
    ∃ L : ℝ,0≤L ∧ ∀ (n : ℕ) (t : ℝ),0≤t → t≤B*n → (1+t)^3*Real.exp (-α*(↑(n/5):ℝ))≤L := by
  let A := 1+4*B+15*B/α
  have hA : 0≤A := by dsimp only [A]; positivity
  have hdiv : 15*B/α*α=15*B := div_mul_cancel₀ _ ha.ne'
  refine ⟨A^3,by positivity,?_⟩
  intro n t ht hwin
  let r : ℝ := (n/5:ℕ)
  have p : 0≤r := by dsimp only [r]; positivity
  have hn : (n:ℝ)≤5*r+4 := by dsimp only [r]; exact_mod_cast (show n≤5*(n/5)+4 by omega)
  have lin : 1+t≤A*(1+α*r/3) := by
    dsimp only [A]
    nlinarith only [hwin,mul_le_mul_of_nonneg_left hn hb,congrArg (·*r) hdiv,
      div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤15) hb) ha.le,mul_nonneg ha.le p,mul_nonneg hb (mul_nonneg ha.le p)]
  have ee : 1+α*r/3≤Real.exp (α*r/3) := by simpa only [add_comm] using Real.add_one_le_exp (α*r/3)
  have b := pow_le_pow_left₀ (by linarith only [ht] : 0≤1+t) (lin.trans (mul_le_mul_of_nonneg_left ee hA)) 3
  rw [mul_pow,←Real.exp_nat_mul] at b
  change (1+t)^3*Real.exp (-α*r)≤_
  apply (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add,show ((3:ℕ):ℝ)*(α*r/3)+ -α*r=0 by norm_num; ring,Real.exp_zero,mul_one]

theorem physical_cutoff_ballistic_window {ν g e B : ℝ} (hν : 0<ν) (hg : 0≤g) (hs : 3*e<ν^4) (hB : 0≤B) :
    ∃ A : ℝ,0≤A ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (he : ε≤e)
      (t : ℝ) (_ : 0≤t) (_ : t≤B*n) (i j : Site n M),
      let small : 3*ε<ν^4 := lt_of_le_of_lt (by linarith) hs
      let U := hartreeEnergyRoot n M hν hg hε small
      (1+t)^2*|positionReading U U⁻¹ t i j-cutoffPositionReading n M hν hg hε small (n/5) t i j|≤A*ε := by
  obtain ⟨α,ha,C,hC,b⟩ := physical_cutoff_dynamics hν hg hs
  obtain ⟨L,hL,se⟩ := cutoff_exponential_window ha hB
  let J := 1/ν^4+1/ν^3
  have hj : 0≤J := by dsimp only [J]; positivity
  refine ⟨C*J*L,by positivity,?_⟩; intro n M inst ε hε he t ht hw i j small U
  have coef : 1/ν^4+t/ν^3≤J*(1+t) := by
    dsimp only [J]; have p : 0≤t*(1/ν^4) := by positivity
    linarith only [p,show 0≤1/ν^3 by positivity,show (1/ν^4+1/ν^3)*(1+t)=1/ν^4+t/ν^3+t*(1/ν^4)+1/ν^3 by ring]
  let E := Real.exp (-α*(↑(n/5):ℝ))
  have e0 : 0≤E := (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left ((b n M ε hε he (n/5) t ht i j).trans (mul_le_mul_of_nonneg_left coef (by positivity))) (sq_nonneg _)).trans
  calc
    _ = (C*ε*J)*((1+t)^3*E) := by dsimp only [E]; ring
    _ ≤ (C*ε*J)*L := mul_le_mul_of_nonneg_left (se n t ht hw) (by positivity)
    _ = _ := by ring

end
end SlabHeat3D
