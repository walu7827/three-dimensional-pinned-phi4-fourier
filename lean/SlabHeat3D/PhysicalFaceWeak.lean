import SlabHeat3D.FaceWindowLimit
import SlabHeat3D.FaceWeightPair
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

theorem response_vector_cont_all {n M : ℕ} [NeZero M] {e : ℝ} (p : 0<ν) (he : 0≤e)
    (s : 3*e<ν^4) (hn : 0<n) (hl : 0<ℓ) {u : Fin (n+1) → ℂ} (hu : cMass u=1) :
    Continuous (responseVector (M:=M) p he s hn hl hu) := by
  have t := (response_vector_cont (M:=M) p he s hn hl hu).comp_continuous
    (continuous_id'.max (continuous_const (y:=(0:ℝ))))
    (fun t => show (0:ℝ)≤max t 0 from le_max_right t 0)
  refine t.congr fun b => ?_
  change responseVector (M:=M) p he s hn hl hu (max b 0)=_
  unfold responseVector
  simp only [max_eq_left (le_max_right b (0:ℝ))]

private theorem combine_loss {x a u v t : ℂ} {r : ℝ}
    (l : dist x (a*(u-v))<r/2) (e : dist (-a*v) t<r/2) :
    dist x (t+a*u)<r := by
  have m : dist (a*(u-v)) (t+a*u)=dist (-a*v) t := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    ring
  exact (dist_triangle x (a*(u-v)) (t+a*u)).trans_lt
    ((add_lt_add l (m.trans_lt e)).trans_eq (add_halves r))

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
variable (p : 0<ν) (he : ∀ n,0≤ε n)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

/-- R13 (117). The weight is fixed by the original reflected impacts
and A₃. Only the response is projected, and ε² N stays on the high return. -/
theorem face_weak_return
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
    {α : ℝ} (ha : 0<α) (hd : 0<δ) (hB : δ≤B)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      ∃ hn : 0<n,∃ hu : cMass (wrappedWindow g n)=1,
      let u := wrappedWindow g n
      let h := responseVector (M:=m n) p (he n) s hn hl hu
      let v := responseVelocity (M:=m n) (ℓ:=ℓ) p (he n) s u
      let y := parityTimeResponse (ℓ*B) (response_vector_cont (M:=m n) p (he n) s hn hl hu)
      let A := fun η : ℝ => faceHessian (U n s) (η/n)
      let high := fun η => faceAngularDensity n (α*ε n^2) δ B η*
        sourceRead ν 1 (ε n) (B*n) (η/n) (highReturn (U n s) (C₀ n s) (A η) (B*n) (η/n))
      IsSlabResponse (U n s) ν (ε n) ℓ u h v ∧
      (∀ η,ReturnProjection (U n s) (C₀ n s) (A η) (B*n) (η/n)) ∧ Integrable high ∧
      dist (middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (U n s) ν (ε n)))
        (parityTimePair (faceWeightVector p ℓ α δ B) y+
          (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,high η))<r := by
  obtain ⟨Z,c,k,action,t⟩ := face_response_return p he scale hl hr aspect ha hd hB g hg
  intro r rp
  filter_upwards [t _ (half_pos rp),face_window_limit p hl hd B α he scale (half_pos rp)]
    with n q lim
  obtain ⟨s,hn,hu,a,proj,i,_,err⟩ := q
  refine ⟨s,hn,hu,a,proj,i,combine_loss err ?_⟩
  have cy := response_vector_cont_all (M:=m n) p (he n) s hn hl hu
  have e := face_fixed_triangle p hl n (mul_nonneg ha.le (sq_nonneg (ε n))) hd hB
    c k action a.1 cy a.2.2.1 a.2.2.2.1
  rw [e,face_weight_pair p hl hd B α cy]
  exact lim _ cy a.1 a.2.2.2.2.1

end
end SlabHeat3D
