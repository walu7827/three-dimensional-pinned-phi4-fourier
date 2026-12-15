import SlabHeat3D.ScalarLatticeKernel

/-! # M3, Lemma le:return-positive: the frequency mismatch

Paper (proof of Lemma le:return-positive): "For `|p|≥η` one has
`|Ω(k)-Ω(p-k)|≥c|sin(p₁/2) sin(k₁-p₁/2)|`."

With `Ω=√(latticeEnergy m ·)` and total momentum `p=(p₁,0,0)` the two legs
carry `k` and `p-k`; their transverse parts differ only by sign.
-/

namespace SlabHeat3D

theorem lattice_energy_le {m : ℝ} (z : RealTriple) : latticeEnergy m z ≤ m+12 := by
  unfold latticeEnergy
  linarith [Real.neg_one_le_cos z.1,Real.neg_one_le_cos z.2.1,Real.neg_one_le_cos z.2.2]

/-- The squared frequencies differ by `4 sin(p₁/2) sin(k₁-p₁/2)`. -/
theorem lattice_energy_diff (m p k₁ k₂ k₃ : ℝ) :
    latticeEnergy m (k₁,k₂,k₃)-latticeEnergy m (p-k₁,-k₂,-k₃)=
      4*Real.sin (p/2)*Real.sin (k₁-p/2) := by
  unfold latticeEnergy
  simp only [Real.cos_neg]
  have key (u v : ℝ) : -2*Real.cos (u+v)+2*Real.cos (v-u)=4*Real.sin v*Real.sin u := by
    rw [Real.cos_add,Real.cos_sub]; ring
  have := key (k₁-p/2) (p/2)
  rw [show k₁-p/2+p/2=k₁ by ring,show p/2-(k₁-p/2)=p-k₁ by ring] at this
  linarith

/-- **The frequency mismatch**. -/
theorem frequency_mismatch {m : ℝ} (mp : 0<m) (p k₁ k₂ k₃ : ℝ) :
    4/(2*Real.sqrt (m+12))*|Real.sin (p/2)*Real.sin (k₁-p/2)| ≤
      |Real.sqrt (latticeEnergy m (k₁,k₂,k₃))-Real.sqrt (latticeEnergy m (p-k₁,-k₂,-k₃))| := by
  set a := latticeEnergy m (k₁,k₂,k₃)
  set b := latticeEnergy m (p-k₁,-k₂,-k₃)
  have ha : 0<a := lattice_energy_pos mp _
  have hb : 0<b := lattice_energy_pos mp _
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have la : Real.sqrt a ≤ Real.sqrt (m+12) := Real.sqrt_le_sqrt (lattice_energy_le _)
  have lb : Real.sqrt b ≤ Real.sqrt (m+12) := Real.sqrt_le_sqrt (lattice_energy_le _)
  have d : a-b=(Real.sqrt a-Real.sqrt b)*(Real.sqrt a+Real.sqrt b) := by
    nlinarith [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  have e : |a-b|=4*|Real.sin (p/2)*Real.sin (k₁-p/2)| := by
    rw [lattice_energy_diff,mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hs : 0<Real.sqrt (m+12) := Real.sqrt_pos.2 (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← e,d,abs_mul,
    abs_of_pos (by linarith : 0<Real.sqrt a+Real.sqrt b)]
  gcongr
  linarith

end SlabHeat3D
