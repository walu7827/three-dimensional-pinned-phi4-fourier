import SlabHeat3D.PolarSourceReduction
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

open private source_step from SlabHeat3D.PolarSourceReduction

theorem polar_source_reduction (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (small : Tendsto ε atTop (𝓝 0))
    {F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ} {f : Fn} {z : H}
    (odd : ∀ n,∀ s : 3*ε n<ν^4,∀ i j,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
      F n U (packetMirror i) (packetMirror j)= -F n U i j)
    {δ : ℝ} (d : 0<δ) (h : BareCutComparison p he B L η F f z g (δ/2)) :
    PolarSourceReduction p he B L η F z g δ := by
  obtain ⟨κ,fi,Q,c,s,_,v,w⟩ := h
  letI := fi
  have l := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have t := ((l.const_mul 2).add l).const_mul (shortSourceCost ν B)
  rw [mul_zero,zero_add,mul_zero] at t
  obtain ⟨j,b,k⟩ := (w.and (t.eventually (gt_mem_nhds (half_pos d)))).exists
  obtain ⟨α,fa,T,K,a,u,y,q⟩ :=
    polar_remainder_drift p he g hg hm small (Q j) (c j) (s j)
      (by positivity : 0<1/((j:ℝ)+1))
  letI := fa
  refine ⟨α,fa,T,K,a,u,y,?_⟩
  filter_upwards [b,v j,q,eventually_gt_atTop (0:ℕ)] with n h₁ h₂ h₃ hn
  obtain ⟨r,e⟩ := h₁
  obtain ⟨_,h₄,_⟩ := h₂
  refine ⟨r,?_⟩
  exact source_step p (he n) r hn hb (η/n) _ (odd n r) (wrappedWindow g n)
    (Q j) _ _ k.le h₄ (h₃ r) e

variable {ℓ : ℝ} (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

/-- R13 (115), third bullet up to the true detailed balance identity.
The sign of the collision term and the uncut source time are unchanged. -/
theorem face_polar_return (hl : 0<ℓ) (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∃ z : H,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) z ∧
      ∀ δ : ℝ,0<δ → ∀ᶠ L in atTop,PolarSourceReduction (m:=m) p he B L η
        (fun n U => faceHessian U (η/n)) z g δ := by
  obtain ⟨z,a,h⟩ := face_diagonal_return p he scale hm hl hb η g hg
  refine ⟨z,a,fun δ d => ?_⟩
  filter_upwards [h _ (half_pos d)] with L b
  exact polar_source_reduction p he hb g hg hm (flight_coupling_limits he scale).1
    (fun n s => face_hessian_mirror p (he n) s (η/n)) d b

theorem packet_polar_return (hb : 0≤B) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ z : H,BarePositionAction ν p (reflectedBulkSymbol ν B η f) z ∧
      ∀ δ : ℝ,0<δ → ∀ᶠ L in atTop,PolarSourceReduction (m:=m) p he B L η
        (fun n U => bulkHessian U (packetHessian (wrappedWindow g n) f) B (η/n)) z g δ := by
  obtain ⟨z,a,h⟩ := packet_diagonal_return p he scale hm hb η g hg f hf
  refine ⟨z,a,fun δ d => ?_⟩
  filter_upwards [h _ (half_pos d)] with L b
  exact polar_source_reduction p he hb g hg hm (flight_coupling_limits he scale).1
    (fun n s => polar_bulk_mirror p (he n) s (wrappedWindow g n) f B (η/n)) d b

end
end SlabHeat3D
