import SlabHeat3D.TrueForcePower
import SlabHeat3D.ReturnFrequencyTail
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν : ℝ}

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))

variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {B L η : ℝ}

/-- Fixed-frequency conclusion for the entire fourth-input contribution.
The other input degree in (115) is removed under the frequency integral. -/
def TrueFourthLimit (B η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    (z : H) (g : 𝓢(ℝ,ℂ)) : Prop :=
  ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
    let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
    let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) (B*n) (η/n)
    ‖r (cutReturn U (F n U) (B*n) 0 (η/n))+
      r (fourthWick U (packetHessianL2 (wrappedWindow g n) (bareFrameClass z)))‖<δ

private theorem uncut_step {e : ℝ} (v : 0≤e) (s : 3*e<ν^4)
    (hn : 0<n) (hb : 0≤B) (hl : 0≤L) {D : ℝ} (d : 0≤D) (ξ : ℝ)
    (A : Matrix J J ℂ) :
    let U := hartreeEnergyRoot n M p zero_le_one v s
    let r := sourceRead (n:=n) (M:=M) ν 1 e (B*n) ξ
    ReturnWindow U A (B*n) D →
      ‖r (cutReturn U A (B*n) 0 ξ)-r (cutReturn U A (min L (B*n)) 0 ξ)‖≤
        returnTailCost ν B D L := by
  intro U r w
  have m (t) : MemLp (cutReturn U A t 0 ξ) 2 (gibbs n M ν 1 e) :=
    temperate_complex_mem p zero_le_one v (phase_polys_growth (wick_tensor_mem _ _ _))
  have a := source_read_sub p zero_le_one v hn ξ (by positivity : 0≤B*n)
    (m (B*n)) (m (min L (B*n)))
  rw [return_cut_split U A hl,add_sub_cancel_left] at a
  unfold r
  rw [return_cut_split U A hl,←a]
  exact return_read_matrix p v s hn hb
    (by positivity : 0≤13*D*(1+L)^(-((1:ℝ)/13))) (w.2 L hl ξ) ξ

theorem true_fourth_limit (hb : 0≤B) (small : Tendsto ε atTop (𝓝 0))
    {F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ} {z : H} {g : 𝓢(ℝ,ℂ)}
    {D : ℝ} (d : 0≤D)
    (w : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
      ReturnWindow U (F n U) (B*n) D)
    (h : ∀ δ : ℝ,0<δ → ∀ᶠ L in atTop,PolarPhysicalBalance p he B L η F z g δ) :
    TrueFourthLimit p he B η F z g := by
  intro δ dp
  have t : 0<δ/3 := by positivity
  obtain ⟨L,b,hl,tail⟩ := ((h _ t).and (return_tail_small ν B D 1 t)).exists
  rw [mul_one] at tail
  obtain ⟨κ,fi,T,K,_,kp,q,u⟩ := b
  letI := fi
  have a := small.mul_const (Real.sqrt B*Real.sqrt (trueForceCost ν K))
  rw [zero_mul] at a
  filter_upwards [w,u,a.eventually (gt_mem_nhds t),eventually_gt_atTop (0:ℕ)]
    with n window pair cost hn
  obtain ⟨s,j⟩ := pair
  refine ⟨s,?_⟩
  have v := (true_force_read p (he n) s hn hb (η/n) kp (q n)
    (packet_odd_symmetric _) (packet_odd_mirror _)).trans_lt cost
  have l := (uncut_step p (he n) s hn hb hl d (η/n) _ (window s)).trans_lt tail
  have combine {a b c e : ℂ} (j : ‖b+c+e‖<δ/3) (v : ‖e‖<δ/3) (l : ‖a-b‖<δ/3) :
      ‖a+c‖<δ := by
    rw [show a+c=(a-b)+(b+c+e)-e by ring]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans_lt
      ((add_lt_add (add_lt_add l j) v).trans_eq (by ring))
  exact combine j v l

end
end SlabHeat3D
