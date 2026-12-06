import SlabHeat3D.FourthSource
import SlabHeat3D.FaceQuadraticReturn
import SlabHeat3D.PacketQuadraticReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology SchwartzMap
set_option maxHeartbeats 800000

theorem face_fourth_reduction {ν ℓ α δ L : ℝ} (hν : 0<ν) (hl : 0<ℓ)
    (ha : 0<α) (hd : 0<δ) (hL : δ≤L)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let b := faceAngularDensity n (α*ε n^2) δ L
      let f := fourthSourceError U ν (ε n) L (fun η => faceHessian U (η/n)) b
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs)
          (L*n) (η/n) (fourthWick U (faceHessian U (η/n))))
        (fourthWick U (fullReturnHessian U (faceHessian U (η/n)) (L*n) (η/n)))) ∧
      Integrable f ∧ (∫ η,‖f η‖)<r := by
  intro r hr
  filter_upwards [face_quadratic_return_tail hν hl ha hd hL ε m he scale r hr,
    eventually_gt_atTop 0] with n h hn
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U b f
  refine ⟨fun η => fourth_full_projection hν (he n) hs (face_hessian_symmetric _ _) _ _,?_⟩
  unfold f
  rw [fourth_source_error hν (he n) hs hn (hd.le.trans hL)]
  exact h

theorem packet_fourth_reduction {ν ℓ B : ℝ} (hν : 0<ν) (hl : 0<ℓ) (hb : 0≤B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) {f : PacketPoint → ℂ} (c : Continuous f)
    (β : 𝓢(ℝ,ℂ)) :
    ∀ r : ℝ,0<r → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν (zero_le_one : (0:ℝ)≤1) (he n) hs
      let Q := packetHessian (M:=m n) (wrappedWindow g n) f
      let a := fourthSourceError U ν (ε n) B (fun η => bulkHessian U Q B (η/n)) β
      (∀ η,IsHarmonicTwo U
        (duhamelForce U (hartreeProfile n (m n) hν zero_le_one (he n) hs)
          (B*n) (η/n) (fourthWick U (bulkHessian U Q B (η/n))))
        (fourthWick U (fullReturnHessian U (bulkHessian U Q B (η/n)) (B*n) (η/n)))) ∧
      Integrable a ∧ (∫ η,‖a η‖)<r := by
  intro r hr
  filter_upwards [packet_quadratic_return_tail hν hl hb ε m he scale g hg c β r hr,
    eventually_gt_atTop 0] with n h hn
  obtain ⟨hs,h⟩ := h
  refine ⟨hs,?_⟩
  intro U Q a
  refine ⟨fun η => fourth_full_projection hν (he n) hs (bulk_hessian_symmetric (packet_odd_symmetric _) _ _ _) _ _,?_⟩
  unfold a
  rw [fourth_source_error hν (he n) hs hn hb]
  exact h

end
end SlabHeat3D
