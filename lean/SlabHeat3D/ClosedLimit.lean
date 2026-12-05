import SlabHeat3D.ClosedFinite
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

def RowApprox (X K : ℝ) (a : ℕ → Fn) (A : Fn) : Prop :=
  (∀ n,Continuous (a n)) ∧ (∀ n k,‖a n (X,k)‖≤K) ∧
  (∀ᵐ k ∂waveLaw,Tendsto (fun n => a n (X,k)) atTop (𝓝 (A (X,k)))) ∧
  ∀ n,∃ (ι : Type) (_ : Fintype ι) (T : ι → RowTerm),∀ x,a n x=∑ i,rowSymbol (T i) x

private theorem slice {X K : ℝ} {a : ℕ → Fn} {A : Fn} (k : 0≤K) (h : RowApprox X K a A) :
    SliceControl X K a A :=
  wave_slice k (fun n => (h.1 n).comp (continuous_const.prodMk continuous_id)) h.2.1 h.2.2.1

theorem closed_limit {X K : ℝ} {a b c d : ℕ → Fn} {A B C D : Fn} (k : 0≤K)
    (p : RowApprox X K a A) (q : RowApprox X K b B) (r : RowApprox X K c C)
    (s : RowApprox X K d D) :
    Integrable (closedProduct A B C D X) freeLaw ∧
    localFour A B C D X=∫ t,closedProduct A B C D X t ∂freeLaw := by
  have h : ∀ᵐ t ∂freeLaw,Tendsto (fun n => closedProduct (a n) (b n) (c n) (d n) X t)
      atTop (𝓝 (closedProduct A B C D X t)) := by
    filter_upwards [closed_ae p.2.2.1,closed_ae q.2.2.1,closed_ae r.2.2.1,closed_ae s.2.2.1]
      with t u v w y
    exact (((u 0).mul (v 1)).mul (w 2)).mul (y 3)
  have m n := (closed_product_cont (p.1 n) (q.1 n) (r.1 n) (s.1 n) X).aestronglyMeasurable
    (μ:=freeLaw)
  have e (n) (t) : ‖closedProduct (a n) (b n) (c n) (d n) X t‖≤K*K*K*K := by
    simp only [closedProduct,norm_mul]
    gcongr
    · exact p.2.1 n _
    · exact q.2.1 n _
    · exact r.2.1 n _
    · exact s.2.1 n _
  have u := tendsto_integral_of_dominated_convergence (fun _ => K*K*K*K) m
    (integrable_const _) (fun n => Eventually.of_forall (e n)) h
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop m h) (K*K*K*K)
    (h.mono fun t v => le_of_tendsto' v.norm (fun n => e n t)),?_⟩
  apply tendsto_nhds_unique _ u
  apply (local_four_limit (slice k p) (slice k q) (slice k r) (slice k s)).1.congr
  intro n
  obtain ⟨ι,_,T,f⟩ := s.2.2.2 n
  exact closed_finite (p.1 n) (q.1 n) (r.1 n) T f X

end
end SlabHeat3D
