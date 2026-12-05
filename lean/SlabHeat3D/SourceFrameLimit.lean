import SlabHeat3D.SourcePolynomialError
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
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
include scale hl

include hm
/-- Evaluate (51) on the frame defining the original test, which need
not be the auxiliary frame chosen to prove the face propagation. -/
theorem source_frame_limit (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (η : ℝ) :
    let E := fun n => sourceFrameError (wrappedWindow g n) (faceHessian (U n) (η/n))
      (faceImpactSymbol ν ℓ η ℓ)
    (∀ᶠ n in atTop,Integrable (E n) frameLaw) ∧
      Tendsto (fun n => ∫ q,E n q ∂frameLaw) atTop (𝓝 0) := by
  intro E
  let F := faceImpactSymbol ν ℓ η ℓ
  let A := fun n => faceHessian (U n) (η/n)
  have i : ∀ᶠ n in atTop,Integrable (E n) frameLaw := by
    filter_upwards [wrapped_unit g hg] with n u
    apply Integrable.of_bound (source_error_measurable hν ℓ η _ _).aestronglyMeasurable
      (2*((1:ℝ)/2+1/2)^2)
    filter_upwards with q
    rw [Real.norm_of_nonneg (source_error_nonneg _ _ _ _)]
    exact source_error_bound hν ℓ η u _ (packet_action_bound
      (face_hessian_bound hν unitSpring (he n) (hs n) _)) q
  refine ⟨i,tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (integral_nonneg fun _ => source_error_nonneg _ _ _ _),?_⟩⟩
  intro δ hd
  have z := (face_fejer_energy_limit hν ℓ η ℓ).const_mul 4
  rw [mul_zero] at z
  obtain ⟨j,hj⟩ := (z.eventually_lt_const hd).exists
  let P := faceFejer ν ℓ η ℓ j
  let D := matrixSymbolEnergy (faceSymbolDifference F P)
  let H := fun n => frameMass (wrappedWindow g n) (fun a b => A n a b-slabQuantize P a b)
  let R := fun n => sourceFrameError (M:=m n) (wrappedWindow g n) (slabQuantize P) F
  have t : Tendsto (fun n => ∫ q,H n q ∂frameLaw) atTop (𝓝 D) := by
    refine (source_face_hs hν he hs scale hl hm η P).congr' ?_
    filter_upwards [wrapped_unit g hg] with n hn
    exact (frame_mass_integral hn _).symm
  obtain ⟨ip,p⟩ := source_polynomial_error hm g hg P hν ℓ η
  have v := (t.const_mul 2).add (p.const_mul 2)
  have e : 2*D+2*D<δ := by change 4*D<δ at hj; linarith
  filter_upwards [i,ip,v.eventually_lt_const e] with n ia ib h
  have ih : Integrable (H n) frameLaw := frame_mass_integrable _ _
  change 2*(∫ q,H n q ∂frameLaw)+2*(∫ q,R n q ∂frameLaw)<δ at h
  rw [←integral_const_mul,←integral_const_mul,←integral_add (ih.const_mul 2) (ib.const_mul 2)] at h
  exact lt_of_le_of_lt (integral_mono ia ((ih.const_mul 2).add (ib.const_mul 2))
    (fun q => source_error_split _ _ _ _ q)) h

end
end SlabHeat3D
