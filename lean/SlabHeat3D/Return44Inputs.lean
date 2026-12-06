import SlabHeat3D.Return44Domination
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "MatRoot" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ
local notation "SiteRows" => fun n => Iₙ n → Jₙ n → ℂ
local notation "FourRows" => fun n => Fin 4 → SiteRows n

open scoped SchwartzMap
variable {ν ℓ L : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

/-- R14 between (123) and (124). The original integrand is dominated
on the whole interval. At each fixed time the shifts are selected
before taking the size limit. Their actual read still has to vanish. -/
def FixedApprox44 (L η : ℝ) (A : ∀ n,MatRoot n → Sqₙ n) : Prop :=
  ∃ K : ℝ,0≤K ∧
    (∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ t,0≤t →
      ‖sourceRead ν 1 (ε n) (L*n) (η/n) (output44 (W n s) (A n (W n s)) t)‖≤
        domination44 ν L K) ∧
    ∀ t,0≤t → ∀ r : ℝ,0<r →
      ∃ (R : ∀ n,FourRows n) (Q : ∀ n,SiteRows n),shifts44 R Q ∧
        ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
          let f := output44 (W n s) (A n (W n s)) t
          let g := approximation44 (W n s) (R n) (Q n)
          (∀ j,ReturnFrame (R n j) K) ∧ ReturnFrame (Q n) K ∧
          slabPower (referenceGibbs (W n s)) (f-g)<r ∧
          slabPower (gibbs n (m n) ν 1 (ε n)) (f-g)<r ∧
          ‖sourceRead ν 1 (ε n) (L*n) (η/n) f-sourceRead ν 1 (ε n) (L*n) (η/n) g‖<r

include scale

theorem fixed44_input (hl : 0≤L) (η : ℝ) (A : ∀ n,MatRoot n → Sqₙ n)
    (aux : ∀ (e : ℕ → ℝ) (b : ∀ n,0≤e n) (s : ∀ n,3*e n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
        let V := fun n => hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)
        (∃ K,Finite44 (fun n => A n (V n)) K) ∧
        ∀ n i j,A n (V n) (packetMirror i) (packetMirror j)= -A n (V n) i j) :
    FixedApprox44 p a L η A := by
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
  let C := rowBound44 ν K
  have cp : 0≤C := le_trans (by
    have h : 0≤shortPropagationBound ν := (sq_nonneg _).trans (le_max_left _ _)
    exact add_nonneg h (by norm_num : (0:ℝ)≤2)) (le_max_left _ _)
  refine ⟨C,cp,?_,?_⟩
  · filter_upwards [small,uniform44_rows p b s k,eventually_gt_atTop 0] with n h g hn
    refine ⟨h,fun t ht => ?_⟩
    have w := original44_source p (b n) (s n) (odd n) t cp (g t ht).1 (g t ht).2 hn hl (η/n)
    have root : hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)=W n h := same n h
    simp only [root,show e n=ε n from if_pos h] at w
    exact w
  intro t ht r hr
  obtain ⟨d,hd,i,j⟩ := small44_error z ν C L hr
  obtain ⟨R,Q,g,w⟩ := finite44_rows p b s v k ht hd
  refine ⟨R,Q,g,?_⟩
  filter_upwards [small,w,j,eventually_gt_atTop 0] with n h y l hn
  have x := approximation44_power p (b n) (s n) (odd n) t y.1 y.2
  have f := approximation44_source p (b n) (s n) (odd n) t y.1 y.2 hn
    (by positivity : 0≤L*n) (η/n)
  have eqn : e n=ε n := if_pos h
  have root : hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)=W n h := same n h
  simp only [root,eqn] at x f
  refine ⟨h,fun j => (y.1 j).second,y.2.second,x.1.trans_lt i,x.2.trans_lt l.1,?_⟩
  exact f.trans_lt ((mul_le_mul_of_nonneg_right
    (short_window_rate (ξ:=η/n) n hl (a n)).1 (Real.sqrt_nonneg _)).trans_lt l.2)

theorem fixed44_face (hl : 0≤L) (hp : 0<ℓ) (hm : Tendsto m atTop atTop) (η : ℝ) :
    FixedApprox44 (m:=m) p a L η (fun n V => Matrix.of (faceHessian V (η/n))) := by
  apply fixed44_input p a scale hl
  intro e b s v
  exact ⟨⟨3,finite44_face p b s v hp hm η⟩,fun n => face_hessian_mirror p (b n) (s n) _⟩

theorem fixed44_packet (hl : 0≤L) {D : ℝ} (hd : 0≤D)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (η : ℝ) :
    FixedApprox44 (m:=m) p a L η (fun n V => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) L (η/n))) := by
  apply fixed44_input p a scale hl
  intro e b s v
  obtain ⟨K,h⟩ := finite44_bulk p b s v hd hl aspect g hg f hf
  exact ⟨⟨K,h η⟩,fun n => polar_bulk_mirror p (b n) (s n) _ _ _ _⟩

end
end SlabHeat3D.EulerSum
