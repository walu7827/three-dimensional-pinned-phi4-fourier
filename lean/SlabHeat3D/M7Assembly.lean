import SlabHeat3D.M7Thick
import SlabHeat3D.M6Width259

/-! # M7 assembly: the kinetic slab at `α=0`

R27 (259) gives `G^{kin}_ℓ(α)=G_ℓ(α)` for `α>0`; `slab_width_continuous` gives
`G_ℓ(α)→G_ℓ(0)=\min\mathcal D_0` as `α↓0`. Hence the kinetic measurement converges to
`G_ℓ(0)`, and along an Estimate 4.1 sequence the intercept is `𝒢=G_ℓ(0)`.
Together with (261)–(262) in `M7Thick`: `0<G_ℓ(0)` and `ℓG_ℓ(0)→K=⟨v,A_-^{-1}v⟩`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
open scoped Real Topology

section Physical
variable {ν ℓ : ℝ} (p : 0<ν)
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ)

include a scale hd aspect hl in
/-- **M7, continuity at `α=0`:** `G^{kin}_ℓ(α)→G_ℓ(0)` as `α↓0`. -/
theorem m7_kinetic_zero_width :
    Tendsto (kineticWidth p ℓ) (𝓝[>] 0) (𝓝 (zeroWidth p ℓ)) := by
  refine (slab_width_continuous p hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0<α)
  rw [m6_r27_259 p a scale hd aspect hl hα, slabWidth, dif_pos hα]

include a scale hd aspect hl in
/-- **M7, the intercept:** along an Estimate 4.1 sequence, `𝒢=G_ℓ(0)`, and
consequently `0<𝒢`. -/
theorem m7_intercept_eq {b C 𝒢 : ℝ} (hb : 0<b)
    (A : PoissonApproximation ν 1 (fun n => n) m ε b C 𝒢) :
    𝒢=zeroWidth p ℓ ∧ 0<𝒢 := by
  have h := (intercept_kinetic_identification p a scale hd aspect hl hb A).2
  have e := tendsto_nhds_unique h (m7_kinetic_zero_width p a scale hd aspect hl)
  exact ⟨e, e ▸ zero_width_pos p hl⟩

end Physical

end
end SlabHeat3D
