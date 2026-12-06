import SlabHeat3D.BareTimePass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "Field₀" => ℝ → Fn

/-- On one good position slice the wave exceptional set works for
every short time. The test will be chosen after the slice. -/
structure BareSliceLine (X L : ℝ) (a : ℕ → Field₀) (f : Field₀) : Prop where
  cont : ∀ j,Continuous (Function.uncurry (a j))
  bound : ∃ K : ℝ,0≤K ∧ ∀ j t,t ∈ Icc (0:ℝ) L → ∀ k : SlabWave,‖a j t (X,k)‖≤K
  limit : ∀ᵐ k : SlabWave ∂waveLaw,∀ t ∈ Icc (0:ℝ) L,
    Tendsto (fun j => a j t (X,k)) atTop (𝓝 (f t (X,k)))

variable {a b : ℕ → Field₀} {f g : Field₀}

theorem bare_slice_line (h : RayShortLimit L a f) : ∀ᵐ X ∂cellLaw,BareSliceLine X L a f := by
  obtain ⟨K,p,u⟩ := h.bound
  filter_upwards [ray_cell_interior,Measure.ae_ae_of_ae_prod h.limit] with X hx v
  exact ⟨h.cont,⟨K,p,fun j t ht k => u j t ht (X,k) ⟨hx.1.le,hx.2.le⟩⟩,v⟩

theorem bare_slice_fixed {f : Fn} (h : Continuous f) : BareSliceLine X L (fun _ _ => f) (fun _ => f) := by
  have c : Continuous (fun k : SlabWave => f (X,k)) := h.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact ⟨fun _ => h.comp continuous_snd,⟨|K|,abs_nonneg _,fun _ _ _ k =>
    (b k trivial).trans (le_abs_self _)⟩,ae_of_all _ fun _ _ _ => tendsto_const_nhds⟩

theorem bare_slice_mul (h : BareSliceLine X L a f) (v : BareSliceLine X L b g) :
    BareSliceLine X L (fun j t z => a j t z*b j t z) (fun t z => f t z*g t z) := by
  obtain ⟨K,p,u⟩ := h.bound
  obtain ⟨H,q,w⟩ := v.bound
  refine ⟨fun j => (h.cont j).mul (v.cont j),⟨K*H,mul_nonneg p q,fun j t ht k => ?_⟩,
    (h.limit.and v.limit).mono fun _ r t ht => (r.1 t ht).mul (r.2 t ht)⟩
  rw [norm_mul]
  exact mul_le_mul (u j t ht k) (w j t ht k) (norm_nonneg _) p

theorem bare_slice_add (h : BareSliceLine X L a f) (v : BareSliceLine X L b g) :
    BareSliceLine X L (fun j t z => a j t z+b j t z) (fun t z => f t z+g t z) := by
  obtain ⟨K,p,u⟩ := h.bound
  obtain ⟨H,q,w⟩ := v.bound
  exact ⟨fun j => (h.cont j).add (v.cont j),⟨K+H,add_nonneg p q,fun j t ht k =>
    (norm_add_le _ _).trans (add_le_add (u j t ht k) (w j t ht k))⟩,
    (h.limit.and v.limit).mono fun _ r t ht => (r.1 t ht).add (r.2 t ht)⟩

theorem bare_slice_link {H : Side} {r : ℕ → ℝ → Side} {s : ℝ → Side}
    (c : ∀ i,Continuous (fun z => H z i))
    (h : ∀ i,BareSliceLine X L (fun j t z => r j t (reverseWave z) i)
      (fun t z => s t (reverseWave z) i)) :
    BareSliceLine X L (fun j t => shiftLink H (r j t)) (fun t => shiftLink H (s t)) := by
  change BareSliceLine X L (fun j t z => shiftLink H (r j t) z) (fun t z => shiftLink H (s t) z)
  simp only [shiftLink,Fintype.sum_bool]
  exact bare_slice_add (bare_slice_mul (bare_slice_fixed (c true)) (h true))
    (bare_slice_mul (bare_slice_fixed (c false)) (h false))

end
end SlabHeat3D
