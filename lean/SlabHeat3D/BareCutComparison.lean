import SlabHeat3D.BareFrameSource
import SlabHeat3D.BarePositionRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

open scoped SchwartzMap
local notation "Sites" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Sites n))
variable {B η : ℝ} {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

/-- R13 (115) before removing the remaining polarizations. The term
added to the actual short return has the plus sign. Both source reads
use the whole interval Bn. Q is fixed before n varies. -/
def BareCutComparison (B L η : ℝ) (F : ∀ n,Matrix (Sites n) (Sites n) ℝ → Matrix (E n) (E n) ℂ) (f : Fn) (z : H)
    (g : 𝓢(ℝ,ℂ)) (δ : ℝ) : Prop :=
  ∃ (κ : ℕ → Type) (_ : ∀ j,Fintype (κ j)) (Q : ∀ j,κ j → SlabMode),
    (∀ j a,∃ b : ℤ,∃ c : ℂ,∀ y,(Q j a).coeff y=c*fourier b (unitAngle y)) ∧
    (∀ j x i k,slabSymbol (Q j) (reverseWave x) k i=slabSymbol (Q j) x i k) ∧
    RayFrozenRead m ν (shiftSpan B L) (branchMatrix f) Q ∧
    (∀ j,RaySourceError p he B L η F (Q j) (1/((j:ℝ)+1))) ∧
    ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
      let T := B*n
      let u := wrappedWindow g n
      let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) T (η/n)
      ‖r (cutReturn U (F n U) (min L T) 0 (η/n))+
        r (fourthWick U (packetHessianL2 u (bareFrameClass z)))-
        r (fourthWick U (bareFrameRemainder u (Q j)))‖<δ

theorem bare_cut_comparison (hb : 0≤B) {F : ∀ n,Matrix (Sites n) (Sites n) ℝ → Matrix (E n) (E n) ℂ} {f : Fn} {z : H}
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (a : RayShortReturn p he B L η F (branchMatrix f))
    (d : MemLp (D ν (shiftSpan B L) f) 2 μ) {δ : ℝ}
    (b : shortSourceCost ν B*(Real.sqrt 2*‖d.toLp _+z‖)<δ) :
    BareCutComparison p he B L η F f z g δ := by
  obtain ⟨κ,fi,Q,c,s,h,v⟩ := a
  letI := fi
  refine ⟨κ,fi,Q,c,s,h,v,?_⟩
  have t := ((bare_frozen_frame d h).add_const (bareFrameClass z)).norm
  have e : ‖bareFrameClass (d.toLp _)+bareFrameClass z‖=‖d.toLp _+z‖ := by
    rw [←map_add,LinearIsometry.norm_map]
  rw [e] at t
  have r : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have w := r.add ((t.const_mul (Real.sqrt 2)).const_mul (shortSourceCost ν B))
  rw [zero_add] at w
  filter_upwards [w.eventually (gt_mem_nhds b)] with j hj
  filter_upwards [v j,wrapped_unit g hg,eventually_gt_atTop (0:ℕ)] with n hn hu np
  obtain ⟨q,_,u⟩ := hn
  refine ⟨q,?_⟩
  dsimp only
  exact (bare_frame_source p (he n) q np hb _ hu (Q j) (bareFrameClass z) _).trans_lt
    ((add_lt_add_left u _).trans hj)

end
end SlabHeat3D
