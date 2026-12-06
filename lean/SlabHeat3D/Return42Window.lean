import SlabHeat3D.Return42Clock
import SlabHeat3D.Return42Source
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

omit [NeZero M] in
/-- Division by the paper's m_F is harmless even when it is zero.
In that case the diagonal itself is zero. -/
theorem normalize42 {d : S → ℂ} {K m : ℝ} (hk : 0≤K) (hm : 0≤m)
    (hd : ∀ i,‖d i‖≤K*m) (odd : ∀ i,d (mirrorSite i)= -d i) :
    ∃ f : S → ℂ,(∀ i,‖f i‖≤K) ∧ (∀ i,f (mirrorSite i)= -f i) ∧ d=fun i => (m:ℂ)*f i := by
  rcases hm.eq_or_lt with e|p
  · subst m
    exact ⟨fun _ => 0,fun _ => by simpa using hk,fun _ => by simp,
      funext fun i => by simpa using (show d i=0 from norm_le_zero_iff.mp (by simpa using hd i))⟩
  refine ⟨fun i => d i/(m:ℂ),fun i => ?_,fun i => by simp only [odd,neg_div],funext fun i => ?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_le_iff₀ p]
    exact hd i
  · have : (m:ℂ)≠0 := by exact_mod_cast p.ne'
    field_simp

theorem read42_window {T m D : ℝ} (hn : 0<n) (ht : 0≤T) (hm : 0≤m)
    (ξ : ℝ) (f : S → ℂ)
    (bound : ∀ t,0≤t → ‖sourceRead ν 1 ε T ξ (output42 U f t)‖≤D) :
    ‖read42 U ν ε T ξ (fun i => (m:ℂ)*f i)‖≤T*m*D := by
  have a (t) (h : 0≤t) :
      ‖portPhase ξ t*sourceRead ν 1 ε T ξ (output42 U (fun i => (m:ℂ)*f i) t)‖≤m*D := by
    rw [output42_scale hν he hs,output42,(oscillatory_reads hν he hn ht ξ).scale
      (fourth_input_poly hν he hs (hessian42 U f t)),norm_mul,port_phase_unit,one_mul,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (bound t h) hm
  unfold read42
  apply le_trans (norm_integral_le_of_norm_le_const (C:=m*D) ?_)
  · simp [Real.volume_real_Ioc,ht,mul_comm,mul_left_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t b
    exact a t b.1.le

/-- R14 (122) before taking limits. The same T m_F controls both
the crude frequency majorant and the estimate at every fixed R. -/
theorem window42 (ν K L A : ℝ) (hν : 0<ν) (hk : 0≤K) (hl : 0≤L) (ha : 0≤A) :
    ∃ E C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0≤C ∧
    ∀ (n M : ℕ) [NeZero M] (ε ξ m : ℝ) (he : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (d : Site n M → ℂ), 0<n → (n:ℝ)≤A*M → 0≤m → (∀ i,‖d i‖≤K*m) →
      (∀ i,d (mirrorSite i)= -d i) →
      let W := hartreeEnergyRoot n M hν zero_le_one he hs
      let z := read42 W ν ε (L*n) ξ d
      ‖z‖≤L*n*m*C ∧ ∀ R,1≤R → R≤L*n → ‖z‖≤L*n*m*(C*rate42 n ε ξ R) := by
  obtain ⟨E,C,p,s,c,h⟩ := normalized42_source ν K L A hν hl ha
  refine ⟨E,C,p,s,c,?_⟩
  intro n M _ ε ξ m he small hs d hn size hm hd odd
  obtain ⟨f,b,o,rfl⟩ := normalize42 hk hm hd odd
  have g := h n M ε ξ he small hs f hn size b o
  exact ⟨read42_window hν he hs hn (by positivity) hm ξ f (fun t ht => (g t ht).1),
    fun R hr rt => read42_window hν he hs hn (by positivity) hm ξ f
      (fun t ht => (g t ht).2 R hr rt)⟩

end
end SlabHeat3D.EulerSum
