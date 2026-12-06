import SlabHeat3D.Return44LocalMean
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

/-- The cutoff H affects only the outer clock. The inner source still
runs to L n. This identifies the integral with the truncated piece of
the exact fourth projection before taking any limit. -/
theorem integrand44_read (hl : 0≤L) (η H : ℝ) (A : ∀ n,MatRoot n → Sqₙ n)
    {n : ℕ} (hn : 0<n) (s : 3*ε n<ν^4) :
    IntegrableOn (integrand44 (m:=m) p a L η A n) (Ioc 0 H) ∧
    (∫ t in Ioc 0 H,integrand44 (m:=m) p a L η A n t)=
      sourceRead ν 1 (ε n) (L*n) (η/n)
        (energyAppellTensor (W n s) (referenceGibbs (W n s))
          (integrated44 (W n s) (A n (W n s)) H (η/n))) := by
  unfold integrand44 IntegrableOn
  simp only [dif_pos s]
  exact (output44_average (M:=m n) p (a n) s (A n (W n s)) H (η/n)).2 _
    (oscillatory_reads (M:=m n) p (a n) hn (by positivity : 0≤L*n) (η/n))

include scale

/-- R14 (124) conditional only on the outstanding harmonic square
estimate in (121). There is no time-uniform choice of local shifts. -/
theorem fixedWindow44_of_mean (hl : 0<L) (mean : Mean44 (m:=m) p a L) {η : ℝ}
    {A : ∀ n,MatRoot n → Sqₙ n} (dom : FixedApprox44 p a L η A)
    (loc : LocalApprox44 p a L η A) (H : ℝ) :
    Tendsto (fun n => ∫ t in Ioc 0 H,integrand44 (m:=m) p a L η A n t) atTop (𝓝 0) := by
  obtain ⟨K,_,w,_⟩ := dom
  have c : Integrable (fun _ : ℝ => domination44 ν L K) (volume.restrict (Ioc 0 H)) :=
    integrableOn_const (by simp)
  rw [←show (∫ _ in Ioc 0 H,(0:ℂ))=0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => domination44 ν L K) _ _ c
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact point44_of_mean p a scale hl mean loc h.1.le
  · filter_upwards [w,eventually_gt_atTop 0] with n g hn
    obtain ⟨s,_⟩ := g
    exact (integrand44_read p a hl.le η H A hn s).1.aestronglyMeasurable
  · filter_upwards [w] with n g
    obtain ⟨s,b⟩ := g
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    rw [integrand44,dif_pos s,norm_mul,port_phase_unit,one_mul]
    exact b t h.1.le

theorem face44_window_of_mean (hl : 0<L) (hp : 0<ℓ) (hm : Tendsto m atTop atTop)
    (mean : Mean44 (m:=m) p a L) (η H : ℝ) :
    Tendsto (fun n => ∫ t in Ioc 0 H,integrand44 (m:=m) p a L η
      (fun j V => Matrix.of (faceHessian V (η/j))) n t) atTop (𝓝 0) :=
  fixedWindow44_of_mean p a scale hl mean (fixed44_face p a scale hl.le hp hm η)
    (local44_face p a scale hl.le hp hm η) H

theorem packet44_window_of_mean (hl : 0<L) {D : ℝ} (hd : 0≤D)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f)
    (mean : Mean44 (m:=m) p a L) (η H : ℝ) :
    Tendsto (fun n => ∫ t in Ioc 0 H,integrand44 (m:=m) p a L η
      (fun j V => Matrix.of (bulkHessian V (packetHessian (wrappedWindow g j) f) L (η/j))) n t)
        atTop (𝓝 0) :=
  fixedWindow44_of_mean p a scale hl mean (fixed44_packet p a scale hl.le hd aspect g hg f hf η)
    (local44_packet p a scale hl.le hd aspect g hg f hf η) H

end
end SlabHeat3D.EulerSum
