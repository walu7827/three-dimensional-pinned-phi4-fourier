import SlabHeat3D.BareRayPolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix

local notation "μ" => cellLaw.prod waveLaw

/-- All polynomial tests on the same position slice. The wave L²
convergence will also be needed when applying (79) to the inputs. -/
def BareWaveLimit (X : ℝ) (a : ℕ → PacketPoint → ℂ) (f : PacketPoint → ℂ) : Prop :=
  (∃ p : ∀ j,MemLp (fun k : SlabWave => a j (X,k)) 2 waveLaw,
    ∃ q : MemLp (fun k : SlabWave => f (X,k)) 2 waveLaw,
      Tendsto (fun j => (p j).toLp _) atTop (𝓝 (q.toLp _))) ∧
  ∀ {ι : Type} [Fintype ι] (T : ι → ScalarMode),
    Tendsto (fun j => ∫ k : SlabWave,scalarPolynomial T (X,k)*a j (X,k) ∂waveLaw) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*f (X,k) ∂waveLaw))

theorem bare_wave_limit {a : ℕ → PacketPoint → ℂ} {f : PacketPoint → ℂ}
    (c : ∀ j,Continuous (a j)) {C X : ℝ} (p : 0≤C) (b : ∀ j,∀ k : SlabWave,‖a j (X,k)‖≤C)
    (l : ∀ᵐ k : SlabWave ∂waveLaw,Tendsto (fun j => a j (X,k)) atTop (𝓝 (f (X,k)))) :
    BareWaveLimit X a f := by
  have v (j) : Continuous (fun k : SlabWave => a j (X,k)) :=
    (c j).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,w,_,t⟩ := wave_slice p v b l
  refine ⟨⟨u,w,t⟩,?_⟩
  intro ι fi T
  have g : Continuous (fun k : SlabWave => scalarPolynomial T (X,k)) :=
    (scalar_polynomial_cont T).comp (continuous_const.prodMk continuous_id)
  apply tendsto_integral_of_dominated_convergence (fun k => ‖scalarPolynomial T (X,k)‖*C)
    (fun j => (g.mul (v j)).aestronglyMeasurable) ((bare_wave_integrable g).norm.mul_const C)
  · intro j
    filter_upwards with k
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (b j k) (norm_nonneg _)
  · filter_upwards [l] with k hk
    exact hk.const_mul _

theorem bare_wave_time {L : ℝ} {a : ℕ → ℝ → PacketPoint → ℂ} {f : ℝ → PacketPoint → ℂ}
    (h : RayShortLimit L a f) :
    ∀ᵐ X ∂cellLaw,
      (∀ t ∈ Icc (0:ℝ) L,BareWaveLimit X (fun j => a j t) (f t)) ∧
      BareWaveLimit X (fun j x => ∫ t in Ioc 0 L,a j t x) (fun x => ∫ t in Ioc 0 L,f t x) := by
  have v := ray_short_time h
  obtain ⟨C,p,b⟩ := h.bound
  obtain ⟨D,q,d⟩ := v.bound
  filter_upwards [ray_cell_interior,Measure.ae_ae_of_ae_prod h.limit,
    Measure.ae_ae_of_ae_prod v.limit] with X hx l r
  have u : X ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  refine ⟨?_,bare_wave_limit v.cont q (fun j k => d j (X,k) u) r⟩
  intro t ht
  exact bare_wave_limit (fun j => (h.cont j).comp (continuous_const.prodMk continuous_id))
    p (fun j k => b j t ht (X,k) u) (l.mono fun _ a => a t ht)

end
end SlabHeat3D
