import SlabHeat3D.Haar205Return
import SlabHeat3D.Haar205Multiplier
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ

/-- R23 (205), including the static position row and the signed momentum
row integrated on the whole positive half-line. -/
def infiniteSymbol205 (ν : ℝ) : Sym := fun k => Matrix.of fun i j =>
  if i then -6*(∫ t in Ioi (0:ℝ),returnWave205 ν t k j)
  else if j then 6*(bareFrequency ν (0,k):ℂ)⁻¹*h205 ν 0 k else 0

def infiniteBoard205 (ν : ℝ) : G := sampled205 (infiniteSymbol205 ν)

theorem symbol_cont205 (p : 0<ν) (i j : Bool) :
    Continuous (fun k => infiniteSymbol205 ν k i j) := by
  simp only [infiniteSymbol205,of_apply]
  split
  · obtain ⟨C,_,u,b⟩ := return_decay205 p
    apply continuous_const.mul
    apply continuous_of_dominated (bound:=fun t : ℝ => C*(1+t)^(-(7:ℝ)/6))
    · exact fun k => (return_cont205 p j).curry_left.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact b t ht.le k j
    · exact u
    · exact Eventually.of_forall fun _ => (return_cont205 p j).curry_right
  · split
    · exact (continuous_const.mul ((Complex.continuous_ofReal.comp (omega_cont205 ν)).inv₀
        (fun k => Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,k)).ne'))).mul
          (h_cont205 p).curry_right
    · exact continuous_const

theorem symbol_real205 (p : 0<ν) (k : SlabWave) (i j : Bool) :
    conj (infiniteSymbol205 ν (-k) i j)=infiniteSymbol205 ν k i j := by
  have r : bareFrequency ν (0,-k)=bareFrequency ν (0,k) := reverse_frequency ν (0,k)
  simp only [infiniteSymbol205,of_apply]
  split
  · rw [map_mul,map_neg,map_ofNat,←integral_conj]
    simp_rw [return_sym205 p]
  · split
    · rw [map_mul,map_mul,map_ofNat,map_inv₀,Complex.conj_ofReal,r,h_even205 p,h_real205 p]
    · exact map_zero _

theorem infinite_action205 (p : 0<ν) (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (infiniteBoard205 ν) *ᵥ v) k i=
      ∑ j,infiniteSymbol205 ν (gridPoint 0 k).2 i j*gridPair v k j :=
  sampled_action205 _ (symbol_real205 p) v k i

end
end SlabHeat3D.EulerSum
