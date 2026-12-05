import SlabHeat3D.BareFixedPosition
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- Parseval at zero displacement. On the fixed periodic polynomial
every diagonal site has the same value. In the size limit the zero
Fourier coefficient is the normalized Haar integral. -/
theorem fixed_trace_limit (hm : Tendsto m atTop atTop)
    {A : ∀ n,Matrix (E n) (E n) ℂ} {f : Sym}
    (a : HasBlocks A f) (s : ∀ n,SameShift (A n))
    (c : ∀ i,Continuous (fun k : SlabWave => f (0,k) i i)) :
    Tendsto (fun n => perSiteTrace (A n)) atTop
      (𝓝 (∫ k : SlabWave,∑ i,f (0,k) i i ∂waveLaw)) := by
  let q : FrameSpace := (0,0,0,0)
  have b (i : Bool) := frozen_entry hm (a i i) 0 q
    (by exact ⟨le_rfl,zero_lt_one⟩)
  have v (n) := fixed_trace_diagonal (s n) (frameAddress n (m n) q)
  simp_rw [v]
  rw [integral_finset_sum _ (fun i _ => (c i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine tendsto_finset_sum _ (fun i _ => ?_)
  have e (n) : wrapStep n (m n) 0=0 := by simp [wrapStep]
  simpa only [followStep,e,add_zero,localCoefficient,show q.2.1=0 from rfl,
    show stepWave 0=(fun _ => 1) by funext k; simp [stepWave],map_one,mul_one] using b i

end
end SlabHeat3D
