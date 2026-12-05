import SlabHeat3D.SourceMirror
import SlabHeat3D.FrameHSPair
import SlabHeat3D.GradeReversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

local notation "Quad" => J → J → ℂ
local notation "Ω" => PacketIndex n M × WaveCircle

/-- R13 after (113). The two momentum signs move the harmonic flow
to the other slot. Keep the complex bilinear trace and Wick factor. -/
def reversedQuadraticTrace (F H : Quad) : ℂ :=
  (1/2:ℂ)*((1/slabVolume n M) •
    (∑ i,∑ j,((momentumSign i:ℂ)*(momentumSign j:ℂ)*F i j)*H i j))

private theorem project_pair (A H : Quad) (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) :
    normalizedHSPair A (packetOdd H)=normalizedHSPair A H := by
  let L := fun B : Quad => ∑ i,∑ j,conj (A i j)*B i j
  have t : L (fun i j => H j i)=L H := by
    unfold L
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]
  have m : L (fun i j => packetSym H (packetMirror i) (packetMirror j))= -L (packetSym H) := by
    unfold L
    rw [←Equiv.sum_comp packetMirror]
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←Equiv.sum_comp packetMirror]
    simp only [packet_mirror_twice,odd,map_neg,neg_mul,sum_neg_distrib]
  have u : L (packetSym H)=(L H+L (fun i j => H j i))/2 := by
    simp only [L,packetSym,←mul_div_assoc,mul_add,sum_add_distrib,←sum_div]
  have v : L (packetOdd H)=(L (packetSym H)-
      L (fun i j => packetSym H (packetMirror i) (packetMirror j)))/2 := by
    simp only [L,packetOdd,←mul_div_assoc,mul_add,mul_neg,sum_add_distrib,
      sum_neg_distrib,←sum_div,sub_eq_add_neg]
  unfold normalizedHSPair
  congr 1
  change L (packetOdd H)=L H
  rw [v,m,u,t]
  ring

private theorem flip_packet (u : N → ℂ) (r : N) (p : Face M) (s : Bool) (k : WaveCircle) (i : J) :
    slabPacket u ((r,p,!s),k) i=(momentumSign i:ℂ)*slabPacket u ((r,p,s),k) i := by
  cases i <;> cases s <;> simp [slabPacket,energyPolar,packetMomentum,momentumSign,neg_div]

private theorem flip_overlap (F : Quad) (sym : ∀ i j,F i j=F j i)
    (u : N → ℂ) (r : N) (p : Face M) (s : Bool) (k : WaveCircle) :
    packetOverlap u (fun i j => conj ((momentumSign i:ℂ)*(momentumSign j:ℂ)*F i j))
      ((r,p,s),k)=conj (packetOverlap u F ((r,p,!s),k)) := by
  simp only [packetOverlap,packetRow,map_sum,map_mul,starRingEnd_self_apply,flip_packet,
    Complex.conj_ofReal,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sym j i]
  ring

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

theorem source_trace_frame (ξ : ℝ) (u : N → ℂ) {f : PacketPoint → ℂ} (c : Continuous f) :
    reversedQuadraticTrace (faceHessian W ξ) (packetHessian u f)=
      (1/2:ℂ)*(∫ q,∑ s,packetSample f (frameLabel n M q s)*
        conj (packetOverlap u (faceHessian W ξ) (frameLabel n M q (!s))) ∂frameLaw) := by
  let A := fun i j => conj ((momentumSign i:ℂ)*(momentumSign j:ℂ)*faceHessian W ξ i j)
  have sym (i j) : A i j=A j i := by
    unfold A
    rw [face_hessian_symmetric _ _ i j,mul_comm (momentumSign i:ℂ)]
  have odd (i j) : A (packetMirror i) (packetMirror j)= -A i j := by
    have e (a : J) : momentumSign (packetMirror a)=momentumSign a := by cases a <;> rfl
    simp only [A,e,face_hessian_mirror hν he hs,mul_neg,map_neg]
  have t := packet_hs_pair u A (packet_sample_cont c)
  rw [←project_pair A _ sym odd] at t
  unfold reversedQuadraticTrace
  congr 1
  refine Eq.trans ?_ (t.trans ?_)
  · simp only [normalizedHSPair,A,starRingEnd_self_apply,packetHessian]
  · apply integral_congr_ae
    filter_upwards with q
    exact sum_congr rfl fun s _ => congrArg (_ * ·)
      (flip_overlap _ (face_hessian_symmetric W ξ) u _ _ s _)

end
end SlabHeat3D
