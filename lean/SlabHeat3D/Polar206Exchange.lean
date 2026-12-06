import SlabHeat3D.Polar206Diagonal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)
local notation "B∞" => infiniteSymbol205 ν

def cross206 (ν : ℝ) (k : SlabWave) (s : Bool) :=
  (rate206 ν k s-rate206 ν k (!s))⁻¹ • block206 (infiniteSymbol205 ν k) s (!s)

def exchange206 (ν : ℝ) : Sym := fun k => cross206 ν k true+cross206 ν k false

theorem gap206 (p : 0<ν) (k : SlabWave) (s : Bool) :
    rate206 ν k s-rate206 ν k (!s)≠0 := by
  have u := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,k)).ne'
  cases s <;> simp [rate206,waveSign,←two_mul,u,Complex.I_ne_zero,sub_eq_add_neg]

private theorem one_cross206 (p : 0<ν) (k : SlabWave) (s : Bool) :
    spin206 ν k*cross206 ν k s-cross206 ν k s*spin206 ν k=
      block206 (B∞ k) s (!s) := by
  rw [cross206,mul_smul_comm,smul_mul_assoc,←smul_sub,spin_block206,
    inv_smul_smul₀ (gap206 p k s)]

/-- Exact pointwise commutator, before moving either drift to the open board. -/
theorem exchange_eq206 (p : 0<ν) (k : SlabWave) :
    B∞ k-diagonal206 ν k=spin206 ν k*exchange206 ν k-exchange206 ν k*spin206 ν k := by
  rw [diagonal_eq206 p,exchange206,mul_add,add_mul,add_sub_add_comm,one_cross206 p,one_cross206 p]
  exact sub_eq_iff_eq_add.mpr ((split_blocks206 _).trans (add_comm _ _))

theorem block_cont206 (p : 0<ν) (s r i j : Bool) :
    Continuous (fun k => block206 (B∞ k) s r i j) := by
  simp only [block206,Matrix.mul_apply]
  apply continuous_finset_sum
  intro u _
  apply Continuous.mul _ continuous_const
  exact continuous_finset_sum _ fun v _ => continuous_const.mul (symbol_cont205 p v u)

theorem diagonal_cont206 (p : 0<ν) (i j : Bool) :
    Continuous (fun k => diagonal206 ν k i j) := by
  simp_rw [diagonal_eq206 p,Matrix.add_apply]
  exact (block_cont206 p _ _ _ _).add (block_cont206 p _ _ _ _)

theorem exchange_cont206 (p : 0<ν) (i j : Bool) :
    Continuous (fun k => exchange206 ν k i j) := by
  have a (s : Bool) : Continuous (fun k => rate206 ν k s) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (omega_cont205 ν))
  have b (s : Bool) : Continuous (fun k => cross206 ν k s i j) :=
    (((a s).sub (a (!s))).inv₀ (fun k => gap206 p k s)).mul (block_cont206 p s (!s) i j)
  exact (b true).add (b false)

private theorem conj_block206 (p : 0<ν) (k : SlabWave) (s r i j : Bool) :
    conj (block206 (B∞ (-k)) s r i j)=block206 (B∞ k) (!s) (!r) i j := by
  have a (t i j : Bool) : conj (proj206 t i j)=proj206 (!t) i j := by
    cases t <;> cases i <;> cases j <;> simp [proj206]
    all_goals simp [energyPolar]
  simp only [block206,Matrix.mul_apply,map_sum,map_mul,a,symbol_real205 p]

theorem diagonal_real206 (p : 0<ν) (k : SlabWave) (i j : Bool) :
    conj (diagonal206 ν (-k) i j)=diagonal206 ν k i j := by
  simp only [diagonal_eq206 p,Matrix.add_apply,map_add,conj_block206 p,Bool.not_true,Bool.not_false]
  exact add_comm _ _

theorem exchange_real206 (p : 0<ν) (k : SlabWave) (i j : Bool) :
    conj (exchange206 ν (-k) i j)=exchange206 ν k i j := by
  have r : ω (-k)=ω k := reverse_frequency ν (0,k)
  have a (s : Bool) : conj (rate206 ν (-k) s)=rate206 ν k (!s) := by
    cases s <;> simp [rate206,waveSign,r]
  have b (s : Bool) : conj (cross206 ν (-k) s i j)=cross206 ν k (!s) i j := by
    simp only [cross206,Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_sub,a,conj_block206 p]
  simp only [exchange206,Matrix.add_apply,map_add,b,Bool.not_true,Bool.not_false]
  exact add_comm _ _

end
end SlabHeat3D.EulerSum
