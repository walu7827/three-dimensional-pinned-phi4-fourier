import SlabHeat3D.BareSliceLine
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

local notation "Field₀" => ℝ → Fn

private theorem line_cont {a : Field₀} (h : Continuous (Function.uncurry a)) (x : I) :
    Continuous (fun t => bareGridLine X (a t) x) := by
  unfold bareGridLine
  apply Continuous.div_const
  exact continuous_finset_sum _ fun k _ => continuous_const.mul
    (h.comp (continuous_id.prodMk continuous_const))

theorem bare_four_pass (hm : Tendsto m atTop atTop)
    {a b c d : ℕ → Field₀} {A B C D : Field₀}
    (ha : BareSliceLine X L a A) (hb : BareSliceLine X L b B)
    (hc : BareSliceLine X L c C) (hd : BareSliceLine X L d D) :
    BareTimePass L (fun j n t => bareGridFour X (a j t) (b j t) (c j t) (d j t) n (m n))
      (fun j t => localFour (a j t) (b j t) (c j t) (d j t) X)
      (fun t => localFour (A t) (B t) (C t) (D t) X) := by
  obtain ⟨P,p,u⟩ := ha.bound
  obtain ⟨Q,q,v⟩ := hb.bound
  obtain ⟨R,r,w⟩ := hc.bound
  obtain ⟨S,s,y⟩ := hd.bound
  let K := P+Q+R+S
  have k : 0≤K := by unfold K; linarith
  have ca {g : ℕ → Field₀} {G : Field₀} (h : BareSliceLine X L g G) (j : ℕ) (t : ℝ) :
      Continuous (fun z : SlabWave => g j t (X,z)) :=
    (h.cont j).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have ctl {g : ℕ → Field₀} {G : Field₀} (h : BareSliceLine X L g G)
      (b : ∀ j t,t ∈ Icc (0:ℝ) L → ∀ z : SlabWave,‖g j t (X,z)‖≤K)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) L) :
      SliceControl X K (fun j => g j t) (G t) :=
    wave_slice k (fun j => ca h j t) (fun j => b j t ht) (h.limit.mono fun _ e => e t ht)
  have i j t ht z := (u j t ht z).trans (show P≤K by unfold K; linarith)
  have l j t ht z := (v j t ht z).trans (show Q≤K by unfold K; linarith)
  have o j t ht z := (w j t ht z).trans (show R≤K by unfold K; linarith)
  have e j t ht z := (y j t ht z).trans (show S≤K by unfold K; linarith)
  refine ⟨?_,⟨4*(K^3*K),fun j n t ht =>
    bare_grid_four_bound k (i j t ht) (l j t ht) (o j t ht) (e j t ht)⟩,
    fun j t _ => bare_grid_four_limit hm (ca ha j t) (ca hb j t) (ca hc j t) (ca hd j t),
    fun t ht => (local_four_limit (ctl ha i t ht) (ctl hb l t ht)
      (ctl hc o t ht) (ctl hd e t ht)).1⟩
  intro j n
  simp_rw [bare_grid_four_sum]
  exact continuous_finset_sum _ fun x _ =>
    (((line_cont (ha.cont j) x).mul (line_cont (hb.cont j) x)).mul
      (line_cont (hc.cont j) x)).mul (line_cont (hd.cont j) x)

end
end SlabHeat3D
