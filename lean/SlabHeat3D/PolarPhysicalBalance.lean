import SlabHeat3D.PolarPhysicalReturn
import SlabHeat3D.PolarEndpointBound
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {B η : ℝ}


/-- R13 (115) at fixed frequency. After the two time endpoints and
the phase derivative vanish, the last summand is the actual perturbation
on the bounded quadratic test. It still needs the nonlinear estimate. -/
def PolarPhysicalBalance (B L η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    (z : H) (g : 𝓢(ℝ,ℂ)) (δ : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (T : κ → SlabMode) (K : ℝ),PolarCharacters T ∧ 0≤K ∧
    (∀ n,PairBound (polarTrial (n:=n) (M:=m n) T) K) ∧
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
      let b := hartreePerturbation (hartreeProfile n (m n) p zero_le_one (he n) s)
      let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) (B*n) (η/n)
      ‖r (cutReturn U (F n U) (min L (B*n)) 0 (η/n))+
        r (fourthWick U (packetHessianL2 (wrappedWindow g n) (bareFrameClass z)))+
        (ε n:ℂ)*r (b (fourthWick U (polarTrial T)))‖<δ

theorem polar_physical_balance (hb : 0≤B)
    {F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ} {z : H} {g : 𝓢(ℝ,ℂ)}
    {δ : ℝ} (d : 0<δ) (h : PolarSourceReduction p he B L η F z g (δ/2)) :
    PolarPhysicalBalance p he B L η F z g δ := by
  obtain ⟨κ,fi,T,K,a,u,y,q⟩ := h
  letI := fi
  refine ⟨κ,fi,T,K,a,u,y,?_⟩
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt
  have v : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := ((l.mul_const (polarSize ν K)).const_mul 2).add
    (v.norm.mul_const (Real.sqrt B*polarSize ν K))
  rw [Real.sqrt_zero,norm_zero,zero_mul,mul_zero,zero_mul,zero_add] at t
  filter_upwards [q,t.eventually (gt_mem_nhds (half_pos d)),eventually_gt_atTop (0:ℕ)]
    with n b c hn
  obtain ⟨s,w⟩ := b
  refine ⟨s,?_⟩
  have j := (polar_balance_cost p (he n) s hn hb (η/n) u (y n)).trans_lt c
  have combine {x y z : ℂ} (h₁ : ‖x-y‖<δ/2) (h₂ : ‖y+z‖<δ/2) : ‖x+z‖<δ := by
    rw [show x+z=x-y+(y+z) by ring]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves δ))
  exact combine w j

variable {ℓ : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

theorem face_polar_balance (hl : 0<ℓ) (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : H,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) z ∧
      ∀ δ : ℝ,0<δ → ∀ᶠ L in atTop,PolarPhysicalBalance (m:=m) p he B L η
        (fun n U => faceHessian U (η/n)) z g δ := by
  obtain ⟨z,a,h⟩ := face_polar_return p he scale hm hl hb η g hg
  refine ⟨z,a,fun δ d => ?_⟩
  filter_upwards [h _ (half_pos d)] with L b
  exact polar_physical_balance p he hb d b

theorem packet_polar_balance (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ z : H,BarePositionAction ν p (reflectedBulkSymbol ν B η f) z ∧
      ∀ δ : ℝ,0<δ → ∀ᶠ L in atTop,PolarPhysicalBalance (m:=m) p he B L η
        (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)) z g δ := by
  obtain ⟨z,a,h⟩ := packet_polar_return p he scale hm hb η g hg f hf
  refine ⟨z,a,fun δ d => ?_⟩
  filter_upwards [h _ (half_pos d)] with L b
  exact polar_physical_balance p he hb d b

end
end SlabHeat3D
