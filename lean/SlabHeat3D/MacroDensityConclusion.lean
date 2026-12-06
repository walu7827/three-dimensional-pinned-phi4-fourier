import SlabHeat3D.TimeDensityBounds
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

variable {ν B A H L G : ℝ} {n : ℕ}

/-- R21 (187)–(189). The size threshold, C and vanishing L¹ error
precede the board, its input and the arbitrary measurable set. -/
theorem macro_density_conclusion (hν : 0<ν) (hb : 0<B) (ha : 0≤A)
    (lp : 0≤L) (gp : 0≤G) (hp : 1≤H) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y : DensityInput ν B A H L G n,
      let j := y.density hν
      let g := macroLong n j
      let m := volume.restrict (Icc (0:ℝ) B)
      (∫ t in Icc (densityCut n) (B*n),‖j t‖^2)≤C^2/n ∧
      MemLp g 2 m ∧ (∫ x,‖g x‖^2 ∂m)≤C^2 ∧
      Integrable (fun x => (n:ℂ)*j ((n:ℝ)*x)-g x) m ∧
      (∫ x,‖(n:ℂ)*j ((n:ℝ)*x)-g x‖ ∂m)≤e n ∧
      ∀ E : Set ℝ,MeasurableSet E → E ⊆ Icc 0 (B*n) →
        (∫ t in E,‖j t‖)≤e n+C*Real.sqrt (volume.real E/n) := by
  obtain ⟨C,cp,e,z,p⟩ := density_intervals hν hb ha lp gp hp
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [p,eventually_gt_atTop 0] with n h hn
  intro y
  exact time_bounds_rescale hb hn h.1 cp
    ⟨y.density_cont hν hb hn,(h.2 y).1,(h.2 y).2⟩

/-- R21 §6, on the original scalar (181) only. A moving set of
sublinear length carries vanishing total variation, even when disconnected. -/
theorem sublinear_density_mass (hν : 0<ν) (hb : 0<B) (ha : 0≤A)
    (lp : 0≤L) (gp : 0≤G) (hp : 1≤H)
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (y : ∀ i,DensityInput ν B A H L G (N i)) (E : ℕ → Set ℝ)
    (ms : ∀ᶠ i in atTop,MeasurableSet (E i) ∧ E i ⊆ Icc 0 (B*N i))
    (small : Tendsto (fun i => volume.real (E i)/N i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ t in E i,‖(y i).density hν t‖) atTop (𝓝 0) := by
  obtain ⟨C,_,e,z,p⟩ := macro_density_conclusion hν hb ha lp gp hp
  have t := (z.comp hn).add (small.sqrt.const_mul C)
  simp only [Real.sqrt_zero,mul_zero,add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [hn.eventually p,ms] with i h m
  exact (h (y i)).2.2.2.2.2 _ m.1 m.2

end
end SlabHeat3D
