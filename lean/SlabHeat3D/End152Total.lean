import SlabHeat3D.End152Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

theorem input152_late (hn : 0<n) {ℓ z δ B : ℝ} (hl : 0<ℓ) (hz : 0≤z)
    (d : 0<δ) (hb : δ≤B) (w : Fin (n+1) → ℂ)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    let A := fun η => Matrix.of (totalInput U w z δ B η β l)
    ∀ i j,LatePhaseZero (fun _ => 1) n (B*n) (fun η => A η i j) := by
  have stop (t : ℝ) (ht : B≤t) :
      (∫ η,portPhase η t*faceAngularDensity n z δ B η)=0 := by
    simp_rw [mul_comm (portPhase _ _)]
    exact (face_angular_inversion n hz d hb t (d.le.trans (hb.trans ht))).trans
      (face_record_clock_stop _ _ hb ht)
  have h := late148_total (M:=M) p a s hn hl (d.le.trans hb) w β inv l z δ
    (face_angular_integrable n hz d hb) stop
  intro A i j
  have u := (h ![i,j]).scale 2
  simpa [halfSlots,A,←mul_assoc] using u

/-- R17 (154). The original face density and the prescribed packet
weights kill the terminal term exactly on each board, including t = Bn. -/
theorem r17_end152 (hn : 0<n) {ℓ z δ B : ℝ} (hl : 0<ℓ) (hz : 0≤z)
    (d : 0<δ) (hb : δ≤B) (w : Fin (n+1) → ℂ)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    let A := fun η => Matrix.of (totalInput U w z δ B η β l)
    Integrable (end152 p a s A (B*n)) ∧ (∫ η,end152 p a s A (B*n) η)=0 := by
  exact end152_zero p a s hn _ (input152_late p a s hn hl hz d hb w β inv l)

end
end SlabHeat3D.EulerSum
