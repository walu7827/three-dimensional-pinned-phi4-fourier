import SlabHeat3D.Return44ShiftRows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

def domination44 (ν L K : ℝ) :=
  Real.sqrt L*Real.sqrt (∑ _ : Fin 4 × Fin 3,∑ _ : Fin 4 × Fin 3,
    covarianceBound shape44 shape44 ν (approx44Cost K))

/-- R14 (124), domination at every outer time via (120) and (102).
The terminal time of the source is Ln throughout. -/
theorem original44_source {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) {K : ℝ} (kpos : 0≤K)
    (r : ∀ j,ReturnFrame (native44 U A t j) K) (c : ReturnFrame (cov44 U) K)
    (hn : 0<n) {L : ℝ} (hl : 0≤L) (ξ : ℝ) :
    ‖sourceRead ν 1 ε (L*n) ξ (output44 U A t)‖≤domination44 ν L K := by
  let X := fun j : Fin 4 × Fin 3 =>
    approxGraph44 (native44 U A t) (cov44 U) j.1 j.2 3 (Equiv.refl _)
  let b := fun _ : Fin 4 × Fin 3 => shape44
  have e : (∑ j,(X j).tensor)=slots44 U A t 1 := by
    rw [physical44_exact hν he hs]
    funext a
    have f : (Equiv.refl J) ∘ a=a := rfl
    simp only [X,Fintype.sum_prod_type,sum_apply,approx44_tensor,f,physical44,Pi.smul_apply,
      smul_eq_mul,mul_sum]
  have eqn : diagramSum b X U=output44 U A t := by
    rw [output44,←e,sum44_read]
    rfl
  have o (x) : diagramSum b X U (slabReflection x)= -diagramSum b X U x := by
    rw [eqn]
    exact odd44_test hν he hs (slots44_mirror hν he hs odd t) x
  obtain ⟨m,h⟩ := sum_transition_power hν he hs b X (le_refl 0)
    (fun _ => approx44_ok _ _ _ _ _ _)
    (fun _ => approx44_bound kpos r c _ _ (z:=3) (by norm_num) _) o
  rw [diagram_at_zero hν he hs,eqn] at m h
  exact (source_read_bound hν zero_le_one he hn ξ (by positivity : 0≤L*n) m).trans
    (mul_le_mul (short_window_rate (ξ:=ξ) n hl he).1 (Real.sqrt_le_sqrt h)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem small44_error {e : ℕ → ℝ} (z : Tendsto e atTop (𝓝 0))
    (ν K L : ℝ) {r : ℝ} (hr : 0<r) :
    ∃ d : ℝ,0<d ∧ harmonicError44 ν K d<r ∧ ∀ᶠ n in atTop,
      trueError44 ν (e n) K d<r ∧ Real.sqrt L*Real.sqrt (trueError44 ν (e n) K d)<r := by
  let f := fun x : ℝ × ℝ => trueError44 ν x.1 K x.2
  have c : Continuous f := by unfold f trueError44 harmonicError44; fun_prop
  have v : f (0,0)=0 := by simp [f,trueError44,harmonicError44]
  have a : Tendsto (fun d => f (0,d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have j : Tendsto (fun d => f (0,d)) (𝓝[>] (0:ℝ)) (𝓝 (f (0,0))) :=
      (c.tendsto _).comp (tendsto_const_nhds.prodMk_nhds t)
    rwa [v] at j
  have b := a.sqrt.const_mul (Real.sqrt L)
  rw [Real.sqrt_zero,mul_zero] at b
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0,0<d := self_mem_nhdsWithin
  obtain ⟨d,hd,u,w⟩ := (pos.and
    ((a.eventually_lt_const hr).and (b.eventually_lt_const hr))).exists
  refine ⟨d,hd,by simpa only [f,trueError44,zero_mul,add_zero] using u,?_⟩
  have g : Tendsto (fun n => f (e n,d)) atTop (𝓝 (f (0,d))) :=
    (c.tendsto _).comp (z.prodMk_nhds tendsto_const_nhds)
  exact (g.eventually_lt_const u).and ((g.sqrt.const_mul _).eventually_lt_const w)

end
end SlabHeat3D.EulerSum
