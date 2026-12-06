import SlabHeat3D.Energy220Loss
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "G" => Matrix J J ℝ
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

def top220 (ν : ℝ) : Sym := fun t => of fun i j =>
  if i then 0 else infiniteSymbol205 ν t i j

/-- Off-diagonal exchange for the position row alone, as in (207). -/
def staticX220 (ν : ℝ) : Sym := fun t => of fun i j =>
  if i || j then 0 else infiniteSymbol205 ν t false true / (2*(bareFrequency ν (0,t):ℂ))

def staticExchange220 (ν : ℝ) : G := sampled205 (staticX220 ν)

include p in
theorem static_cont220 (i j : Bool) : Continuous (fun t => staticX220 ν t i j) := by
  have d := (symbol_cont205 p false true).div
    (continuous_const (y:=(2:ℂ)) |>.mul (Complex.continuous_ofReal.comp (omega_cont205 ν)))
    (fun t => mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne'))
  cases i <;> cases j <;> simp only [staticX220,of_apply,Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte] <;>
    first | exact d | exact continuous_const

include p in
theorem static_real220 (t : SlabWave) (i j : Bool) :
    conj (staticX220 ν (-t) i j)=staticX220 ν t i j := by
  have r : bareFrequency ν (0,-t)=bareFrequency ν (0,t) := reverse_frequency ν (0,t)
  simp [staticX220,apply_ite (starRingEnd ℂ),symbol_real205 p,r,map_ofNat]

def staticComm220 (ν : ℝ) : Sym := fun t =>
  spin206 ν t * staticX220 ν t - staticX220 ν t * spin206 ν t

include p in
theorem top_skew220 (t : SlabWave) (i j : Bool) :
    conj ((top220 ν-staticComm220 ν) t j i)= -(top220 ν-staticComm220 ν) t i j := by
  have h := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,t)).ne'
  cases i <;> cases j <;>
    simp [staticComm220,staticX220,top220,spin206,infiniteSymbol205,Matrix.mul_apply,
      h_real205 p,map_ofNat] <;> field_simp <;> ring

open private action_sub206 action_mul206 from SlabHeat3D.Polar206Grid

include p in
theorem static_board220 :
    (sampled205 (staticComm220 ν) : G)=comm207 (bareSpin ν)ᵀ (staticExchange220 ν) := by
  have c : BareGridAction 0 (complexStiffness (staticExchange220 ν : G)) (fun z => staticX220 ν z.2) :=
    sampled_action205 _ (static_real220 p)
  have q := action_sub206 (action_mul206 (spin_action206 p) c) (action_mul206 c (spin_action206 p))
  have r (t : SlabWave) (i j : Bool) :
      conj (staticComm220 ν (-t) i j)=staticComm220 ν t i j := by
    have v : bareFrequency ν (0,-t)=bareFrequency ν (0,t) := reverse_frequency ν (0,t)
    simp [staticComm220,Matrix.mul_apply,static_real220 p,spin206,v,apply_ite (starRingEnd ℂ)]
  have d : BareGridAction 0 (complexStiffness (sampled205 (staticComm220 ν) : G))
      (fun z => staticComm220 ν z.2) := sampled_action205 _ r
  ext x y
  apply Complex.ofReal_injective
  have u (z : J) : energyIndex (packetMomentum z) (packetSite z)=z := by cases z <;> rfl
  have e := bare_action_entry q (packetMomentum x) (packetMomentum y) (packetSite x) (packetSite y)
  have f := bare_action_entry d (packetMomentum x) (packetMomentum y) (packetSite x) (packetSite y)
  rw [u,u] at e f
  exact f.trans e.symm

include p in
theorem static_skew220 :
    let A := (sampled205 (top220 ν) : G)-comm207 (bareSpin ν)ᵀ (staticExchange220 ν)
    Aᵀ= -A := by
  dsimp only
  rw [←static_board220 p]
  have e := sample_add220 (n:=n) (M:=M) (top220 ν-staticComm220 ν) (staticComm220 ν)
  rw [sub_add_cancel] at e
  rw [e,add_sub_cancel_right]
  exact sample_skew220 _ (top_skew220 p)

end
end SlabHeat3D.EulerSum
