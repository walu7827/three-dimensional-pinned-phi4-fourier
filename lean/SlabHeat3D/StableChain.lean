import SlabHeat3D.StableCore
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-! # M3, the proof of (stable): the energy chain along the sequence

Paper (technical.tex): "The real part gives `√n‖B₀u‖=O(1)` … The loss and
compact cross estimates of Lemma le:return-positive give
`liminf Re⟨u,D_n^*u⟩≥0` … Hence the energy equation forces this real part
to zero and `√n‖B₀u‖→0`. The equality case … `‖P_dif M_G d‖=o(1)` … Apply
these bounds to the equation for `u` to obtain `‖Eu‖=o(1)`."

With the equation divided by `n`: `-K u+B^*B u+ε²d=z`, `n‖z‖→0`,
`nε²→ℓ>0`, `liminf⟨u,d⟩≥0`, `‖S‖≤CN`, `‖BS‖≤C√N`, `N≤Cn`, and the equality
case `⟨u,d⟩→0 ⇒ ‖Ed‖→0`.
-/

namespace SlabHeat3D
open Filter Topology
open scoped InnerProductSpace

/-- **The energy chain.** -/
theorem stable_chain {V W : ℕ → Type*} [∀ k,NormedAddCommGroup (V k)] [∀ k,InnerProductSpace ℝ (V k)]
    [∀ k,CompleteSpace (V k)] [∀ k,NormedAddCommGroup (W k)] [∀ k,InnerProductSpace ℝ (W k)]
    [∀ k,CompleteSpace (W k)]
    (K E S : ∀ k,V k →L[ℝ] V k) (B : ∀ k,V k →L[ℝ] W k)
    (hK : ∀ k v,⟪v,K k v⟫_ℝ=0) (hSK : ∀ k,(S k).comp (K k)=E k) (hSE : ∀ k,(S k).comp (E k)=S k)
    (hS : ∀ k,ContinuousLinearMap.adjoint (S k)=-S k)
    (n N ε : ℕ → ℝ) {ℓ C : ℝ} (hℓ : 0<ℓ) (hC : 0 ≤ C) (hn : ∀ k,0<n k) (hN : ∀ k,0 ≤ N k)
    (nε : Tendsto (fun k => n k*ε k^2) atTop (𝓝 ℓ))
    (hNn : ∀ k,N k ≤ C*n k) (hSN : ∀ k,‖S k‖ ≤ C*N k) (hBS : ∀ k,‖(B k).comp (S k)‖ ≤ C*Real.sqrt (N k))
    (u d z : ∀ k,V k) (hu : ∀ k,‖u k‖=1)
    (eq : ∀ k,-(K k) (u k)+(ContinuousLinearMap.adjoint (B k)) ((B k) (u k))+ε k^2 • d k=z k)
    (hz : Tendsto (fun k => n k*‖z k‖) atTop (𝓝 0))
    (dbd : ∃ D,∀ k,‖d k‖ ≤ D)
    (ret : ∀ δ>0,∀ᶠ k in atTop,-δ ≤ ⟪u k,d k⟫_ℝ)
    (eqcase : Tendsto (fun k => ⟪u k,d k⟫_ℝ) atTop (𝓝 0) → Tendsto (fun k => ‖E k (d k)‖) atTop (𝓝 0)) :
    Tendsto (fun k => ⟪u k,d k⟫_ℝ) atTop (𝓝 0) ∧
      Tendsto (fun k => n k*‖B k (u k)‖^2) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖E k (u k)‖) atTop (𝓝 0) := by
  -- the energy identity times `n`
  have en (k : ℕ) : n k*‖B k (u k)‖^2=n k*⟪u k,z k⟫_ℝ-n k*ε k^2*⟪u k,d k⟫_ℝ := by
    rw [stable_energy (hK k) (B k) (eq k),inner_sub_right,real_inner_smul_right]; ring
  have uz (k : ℕ) : |n k*⟪u k,z k⟫_ℝ| ≤ n k*‖z k‖ := by
    rw [abs_mul,abs_of_pos (hn k)]
    refine mul_le_mul_of_nonneg_left ?_ (hn k).le
    calc |⟪u k,z k⟫_ℝ| ≤ ‖u k‖*‖z k‖ := abs_real_inner_le_norm _ _
      _ = ‖z k‖ := by rw [hu k,one_mul]
  have nz : Tendsto (fun k => n k*⟪u k,z k⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact uz k) hz
  -- `⟨u,d⟩→0`
  have ud : Tendsto (fun k => ⟪u k,d k⟫_ℝ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ δ0
    have e1 := ret (δ/2) (by positivity)
    have e2 : ∀ᶠ k in atTop,ℓ/2<n k*ε k^2 := nε.eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop,n k*⟪u k,z k⟫_ℝ<ℓ/2*(δ/2) := nz.eventually (gt_mem_nhds (by positivity))
    obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (e1.and (e2.and e3))
    refine ⟨k₀,fun k hk => ?_⟩
    obtain ⟨a1,a2,a3⟩ := hk₀ k hk
    have B0 : 0 ≤ n k*‖B k (u k)‖^2 := mul_nonneg (hn k).le (sq_nonneg _)
    have up : n k*ε k^2*⟪u k,d k⟫_ℝ ≤ n k*⟪u k,z k⟫_ℝ := by linarith [en k]
    have : ⟪u k,d k⟫_ℝ<δ/2 := by
      by_contra h; push_neg at h
      have : ℓ/2*(δ/2) ≤ n k*ε k^2*⟪u k,d k⟫_ℝ := by
        have := mul_le_mul (le_of_lt a2) h (by positivity) (by linarith)
        linarith
      linarith
    rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith
  -- `n‖Bu‖²→0`
  obtain ⟨D,hD⟩ := dbd
  have ndd : Tendsto (fun k => n k*ε k^2*⟪u k,d k⟫_ℝ) atTop (𝓝 0) := by
    simpa using nε.mul ud
  have nB : Tendsto (fun k => n k*‖B k (u k)‖^2) atTop (𝓝 0) := by
    have := nz.sub ndd
    simp only [sub_zero] at this
    exact this.congr fun k => (en k).symm
  refine ⟨ud,nB,?_⟩
  -- `‖Eu‖→0`
  have Ed := eqcase ud
  have bound (k : ℕ) : ‖E k (u k)‖ ≤ C*Real.sqrt C*Real.sqrt (n k*‖B k (u k)‖^2)+
      C*C*((n k*ε k^2)*‖E k (d k)‖+n k*‖z k‖) := by
    have I := stable_interior (B k) (hSK k) (hSE k) (hS k) (eq k)
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at I
    have s1 : ‖(B k).comp (S k)‖*‖B k (u k)‖ ≤ C*Real.sqrt C*Real.sqrt (n k*‖B k (u k)‖^2) := by
      have : Real.sqrt (N k) ≤ Real.sqrt C*Real.sqrt (n k) := by
        rw [←Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt (hNn k)
      calc ‖(B k).comp (S k)‖*‖B k (u k)‖ ≤ C*Real.sqrt (N k)*‖B k (u k)‖ :=
            mul_le_mul_of_nonneg_right (hBS k) (norm_nonneg _)
        _ ≤ C*(Real.sqrt C*Real.sqrt (n k))*‖B k (u k)‖ := by gcongr
        _ = C*Real.sqrt C*Real.sqrt (n k*‖B k (u k)‖^2) := by
          rw [Real.sqrt_mul (hn k).le,Real.sqrt_sq (norm_nonneg _)]; ring
    have s2 : ‖S k‖*(ε k^2*‖E k (d k)‖+‖z k‖) ≤ C*C*((n k*ε k^2)*‖E k (d k)‖+n k*‖z k‖) := by
      have a : ‖S k‖ ≤ C*C*n k := (hSN k).trans (by nlinarith [hNn k])
      have b : 0 ≤ ε k^2*‖E k (d k)‖+‖z k‖ := by positivity
      calc ‖S k‖*(ε k^2*‖E k (d k)‖+‖z k‖) ≤ C*C*n k*(ε k^2*‖E k (d k)‖+‖z k‖) :=
            mul_le_mul_of_nonneg_right a b
        _ = _ := by ring
    linarith
  have lim : Tendsto (fun k => C*Real.sqrt C*Real.sqrt (n k*‖B k (u k)‖^2)+
      C*C*((n k*ε k^2)*‖E k (d k)‖+n k*‖z k‖)) atTop (𝓝 0) := by
    have t1 := (Real.continuous_sqrt.tendsto 0).comp nB
    simp only [Real.sqrt_zero] at t1
    have t2 := (nε.mul Ed).add hz
    simpa using (t1.const_mul (C*Real.sqrt C)).add (t2.const_mul (C*C))
  exact squeeze_zero (fun k => norm_nonneg _) bound lim

end SlabHeat3D
