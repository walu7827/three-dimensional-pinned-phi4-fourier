import SlabHeat3D.SixthMiddleLimit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Quad" => J → J → ℂ

theorem late148_add {f g : ℝ → ℂ} {N T : ℝ}
    (h : LatePhaseZero (fun _ => 1) N T f) (k : LatePhaseZero (fun _ => 1) N T g) :
    LatePhaseZero (fun _ => 1) N T (fun η => f η+g η) := by
  constructor
  · simp only [mul_add]
    exact h.integrable.add k.integrable
  intro t ht
  simp only [mul_add]
  rw [integral_add (phase_integrable h.integrable N t) (phase_integrable k.integrable N t),
    h.zero t ht,k.zero t ht,add_zero]

theorem late148_input (hn : 0<n) {B : ℝ} {b : ℝ → ℂ} (ib : Integrable b)
    (stop : ∀ t,B≤t → (∫ η,portPhase η t*b η)=0)
    {D : Set ℝ} (ms : MeasurableSet D) (pos : ∀ t ∈ D,0≤t)
    (A : ℝ → Quad) (i : ∀ u v,IntegrableOn (fun t => A t u v) D)
    (u v : J) : LatePhaseZero (fun _ => 1) n (B*n)
      (fun η => b η*integratedHessian D A (η/n) u v) := by
  have q := late_frequency_input (M:=M) hn ib stop ms pos
    (v:=fun t j => A t (j 0) (j 1)) (fun j => i _ _) ![u,v]
  constructor
  · simp only [one_mul]
    exact q.integrable
  · intro t ht
    simp only [one_mul]
    exact q.zero t ht

theorem late148_bulk (hn : 0<n) {ℓ B : ℝ} (hl : 0<ℓ) (hb : 0≤B)
    (w : Fin (n+1) → ℂ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (i j : J) :
    LatePhaseZero (fun _ => 1) n (B*n) (fun η => bulkSumInput U w B η β l i j) := by
  induction l with
  | nil =>
    constructor
    · simp [bulkSumInput]
    · simp [bulkSumInput]
  | cons u l ih =>
    have stop (t : ℝ) (ht : B≤t) : (∫ η,portPhase η t*β u η)=0 := by
      simp_rw [mul_comm (portPhase _ _)]
      exact (inv u t (hb.trans ht)).trans (source_time_stop hl u.inside ht)
    exact late148_add (late148_input hn (β u).integrable stop measurableSet_Ioc
      (fun _ h => h.1.le) (bulkTimeHessian U (packetHessian w (parityPolynomial u.poly)))
      (bulk_time_integrable _ _ B) i j) ih

/-- Supply the late-frequency cancellation required by (181) directly
on the combined input, without separating the signed time density. -/
theorem late148_total (hn : 0<n) {ℓ B : ℝ} (hl : 0<ℓ) (hb : 0≤B)
    (w : Fin (n+1) → ℂ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (z δ : ℝ)
    (ib : Integrable (faceAngularDensity n z δ B))
    (stop : ∀ t,B≤t → (∫ η,portPhase η t*faceAngularDensity n z δ B η)=0)
    (v : Fin 2 → J) :
    LatePhaseZero (fun _ => 1) n (B*n) (fun η =>
      halfSlots (totalInput U w z δ B η β l) v) := by
  have f := late148_input hn ib stop measurableSet_Ioi (fun _ h => le_of_lt h)
    (faceTimeHessian U) (face_time_integrable p zero_le_one a s) (v 0) (v 1)
  simp_rw [integrated_face] at f
  exact (late148_add f ((late148_bulk p a s hn hl hb w β inv l (v 0) (v 1)).scale
    ((n:ℂ)/(n+1)))).scale (1/2)

end
end SlabHeat3D.EulerSum
