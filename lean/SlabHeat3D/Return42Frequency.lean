import SlabHeat3D.Return42Board
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

variable {ν ℓ L A : ℝ} {m : ℕ → ℕ} [∀ n,NeZero (m n)] {e : ℕ → ℝ}
  (p : 0<ν) (he : ∀ n,0≤e n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ))
  (ha : 0≤A) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n)
local notation "W" => fun n (s : 3*e n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s

include scale ha aspect in
/-- Apply the two estimates on the same boards. The small coefficient
is retained until time integration and may vanish at individual frequencies. -/
theorem r14_122 (hl : 0≤L) (F : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → ℝ →
      SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ)
    {K : ℝ} (hk : 0≤K) (r : ℕ → ℝ → ℝ)
    (mr : ∀ n η,0≤r n η ∧ r n η≤(1+|η|)/n)
    (input : ∀ᶠ n in atTop,∀ s : 3*e n<ν^4,
      let V := W n s
      let Z := F n V
      (∀ i j,Measurable (fun η => Z η i j)) ∧
      ∀ η,(∀ i j,Z η i j=Z η j i) ∧
        (∀ i j,Z η (packetMirror i) (packetMirror j)= -Z η i j) ∧
        ∀ i,‖forceDiagonal V (fourthWick V (Z η)) i‖≤K*r n η)
    {b : ℕ → ℝ → ℂ} (ib : ∀ n,Integrable (b n))
    {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η) :
    Vanishes42 (board42 p he L F) b := by
  obtain ⟨E,C,ep,es,cp,h⟩ := window42 ν K L A p hk hl ha
  have van := (flight_coupling_limits he scale).1
  let f := board42 p he L F
  have bound : ∀ᶠ n in atTop,Measurable (f n) ∧ ∀ η,
      ‖f n η‖≤L*C*(1+|η|) ∧
      ∀ R,1≤R → R≤L*n → ‖f n η‖≤L*C*(1+|η|)*rate42 n (e n) (η/n) R := by
    filter_upwards [aspect,input,van.eventually_lt_const ep,eventually_gt_atTop 0]
      with n size u small hn
    have s : 3*e n<ν^4 := by linarith
    obtain ⟨mZ,z⟩ := u s
    change Measurable (fun η => f n η) ∧ _
    simp only [f,board42,dif_pos s]
    refine ⟨read42_measurable p (he n) s hn (by positivity : 0≤L*n)
      (return_input_measurable p (he n) s (fun η => (z η).1) mZ),?_⟩
    intro η
    obtain ⟨sym,odd,d⟩ := z η
    obtain ⟨g,j⟩ := h n (m n) (e n) (η/n) (r n η) (he n) small.le s _ hn size
      (mr n η).1 d (diagonal42_mirror p (he n) s sym odd)
    have k : L*n*r n η*C≤L*C*(1+|η|) :=
      (mul_le_mul_of_nonneg_right (time_mass42 hn hl (mr n η).2) cp).trans_eq (by ring)
    refine ⟨g.trans k,fun R hr rt => (j R hr rt).trans ?_⟩
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right k (rate42_nonneg n (he n) hr)
  have dom := bound.mono (fun _ a => And.intro a.1 (fun η => (a.2 η).1))
  have point (η) : Tendsto (fun n => f n η) atTop (𝓝 0) := by
    rcases hl.eq_or_lt with l|l
    · apply tendsto_const_nhds.congr'
      filter_upwards [dom] with n a
      exact (norm_le_zero_iff.mp (by simpa [←l] using (a.2 η) : ‖f n η‖≤0)).symm
    exact fixed42_limit van l (L*C*(1+|η|)) η (bound.mono fun _ a => (a.2 η).2)
  exact ⟨point,⟨L*C,mul_nonneg hl cp,dom.mono fun _ a => a.2⟩,
    weighted42_limit iw ib bw (mul_nonneg hl cp) dom point⟩

end
end SlabHeat3D.EulerSum
