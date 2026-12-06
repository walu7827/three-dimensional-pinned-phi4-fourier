import SlabHeat3D.Return44LocalError
import SlabHeat3D.ClockFixedWindow
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "MatRoot" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ
variable {ν ℓ L : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

open scoped SchwartzMap

/-- The remaining fixed-time input to (121) is a mirror-odd sum of
single-vertex diagrams with fixed integer offsets. No uniformity in
the approximation tolerance is required of their diagram bound. -/
def LocalApprox44 (L η : ℝ) (A : ∀ n,MatRoot n → Sqₙ n) : Prop :=
  ∀ t,0≤t → ∀ δ : ℝ,0<δ →
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Pattern44) (r : ℕ) (B : ℝ),
      PatternFamily44 u r B ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        localError44 ν (ε n) L η t δ (W n s) (A n (W n s)) (localSum44 u r (W n s))

include scale

theorem local44_input (hm : Tendsto m atTop atTop) (hl : 0≤L) (η : ℝ) (A : ∀ n,MatRoot n → Sqₙ n)
    (aux : ∀ (e : ℕ → ℝ) (b : ∀ n,0≤e n) (s : ∀ n,3*e n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
        let V := fun n => hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)
        (∃ K,Finite44 (fun n => A n (V n)) K) ∧
        ∀ n i j,A n (V n) (packetMirror i) (packetMirror j)= -A n (V n) i j) :
    LocalApprox44 p a L η A := by
  intro t ht δ hd
  have z := (flight_coupling_limits a scale).1
  have u := z.const_mul 3
  rw [mul_zero] at u
  have small := u.eventually_lt_const (by positivity : 0<ν^4)
  let e := fun n => if 3*ε n<ν^4 then ε n else 0
  have b (n) : 0≤e n := by unfold e; split; exact a n; exact le_rfl
  have s (n) : 3*e n<ν^4 := by unfold e; split; assumption; rw [mul_zero]; positivity
  let V := fun n => hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)
  have same (n) (h : 3*ε n<ν^4) : V n=W n h := by
    have eqn (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (sx : 3*x<ν^4) (sy : 3*y<ν^4)
        (g : x=y) : hartreeEnergyRoot n (m n) p zero_le_one hx sx=
          hartreeEnergyRoot n (m n) p zero_le_one hy sy := by subst y; rfl
    exact eqn _ _ _ _ _ _ (if_pos h)

  have v : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [e,h])
  obtain ⟨⟨K,k⟩,odd⟩ := aux e b s v
  obtain ⟨ι,j,u,r,B,h,w⟩ := local44_small p b v hm hl η s k odd ht hd
  refine ⟨ι,j,u,r,B,h,?_⟩
  filter_upwards [small,w] with n qn l
  refine ⟨qn,?_⟩
  have root : hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)=W n qn := same n qn
  simpa only [root,show e n=ε n from if_pos qn] using l

theorem local44_face (hl : 0≤L) (hp : 0<ℓ) (hm : Tendsto m atTop atTop) (η : ℝ) :
    LocalApprox44 (m:=m) p a L η (fun n V => Matrix.of (faceHessian V (η/n))) := by
  apply local44_input p a scale hm hl
  intro e b s v
  exact ⟨⟨3,finite44_face p b s v hp hm η⟩,fun n => face_hessian_mirror p (b n) (s n) _⟩

theorem local44_packet (hl : 0≤L) {D : ℝ} (hd : 0≤D)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (η : ℝ) :
    LocalApprox44 (m:=m) p a L η (fun n V => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) L (η/n))) := by
  apply local44_input p a scale (clock_transverse_growth hd m aspect) hl
  intro e b s v
  obtain ⟨K,h⟩ := finite44_bulk p b s v hd hl aspect g hg f hf
  exact ⟨⟨K,h η⟩,fun n => polar_bulk_mirror p (b n) (s n) _ _ _ _⟩

end
end SlabHeat3D.EulerSum
