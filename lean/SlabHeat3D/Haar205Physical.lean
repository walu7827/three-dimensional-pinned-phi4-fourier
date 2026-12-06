import SlabHeat3D.Haar205Board
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

/-- The literal Haar formula of R23. Reindex x by -x to pass from
localCoefficient to the paper's H_t(x). -/
theorem h_formula205 (p : 0<ν) (t : ℝ) (k : SlabWave) :
    h205 ν t k=∑' x : RelativeStep,conj (stepWave x k)*
      (∫ q,stepWave x q*((Real.cos (t*bareFrequency ν (0,q)):ℂ)/
        (bareFrequency ν (0,q):ℂ)^2) ∂waveLaw)^3 := by
  unfold h205 haarCube205
  rw [←(Equiv.neg RelativeStep).tsum_eq]
  apply tsum_congr
  intro x
  have a (q) : stepWave (-x) q=conj (stepWave x q) := by
    simp only [stepWave,Prod.fst_neg,Prod.snd_neg,fourier_neg,map_mul]
  change stepWave (-x) k*localCoefficient (link205 ν t) 0 (-x)^3=_
  simp only [a,localCoefficient,starRingEnd_self_apply,link_cos205 p]
  simp_rw [mul_comm (stepWave x _)]

include scale hd aspect hg in
/-- R23 (205) for both separate (111) inputs, at every fixed layer and frequency. -/
theorem r23_205 (hb : 0<B) (u : FixedProduct (ℓ*B)) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ h : Fin (layerPred j+3),
      let A := W n s
      let V := fun f => (slabV195 A B (η/n) (halfSlots f) j).val
      let e := fun x => layerSize (leg194 (localMatrix203 A B-infiniteBoard205 ν) h x)
      e (V (faceHessian A (η/n)))<r ∧
      e (V (productInput A (wrappedWindow g n) B η u))<r := by
  obtain ⟨C,_,_,_,q⟩ := r23_201 p a scale hd aspect g hg hb u j
  filter_upwards [board_limit205 p a scale hd aspect hb η C hr,q] with n z y
  obtain ⟨s,b⟩ := y
  exact ⟨s,fun h => ⟨z s _ h _ (b η).2.1,z s _ h _ (b η).2.2⟩⟩

include scale hd aspect hg in
/-- The same replacement for the original weighted sum, before frequency integration. -/
theorem r23_205_total (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ h : Fin (layerPred j+3),
      layerSize (leg194 (localMatrix203 (W n s) B-infiniteBoard205 ν) h (K₀ n s β l η j))<r := by
  obtain ⟨b,_,_,_,_,q⟩ := r23_201_total p a scale hd aspect g hg ha d hB β l j
  filter_upwards [board_limit205 p a scale hd aspect (d.trans_le hB) η (b η) hr,q] with n z y
  obtain ⟨s,w⟩ := y
  exact ⟨s,fun h => z s _ h _ (w η).2⟩

end
end SlabHeat3D.EulerSum
