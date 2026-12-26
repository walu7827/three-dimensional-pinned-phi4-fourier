import SlabHeat3D.M4DirStrictFr

/-!
# M4: le:dir-strict in the form used by the level inequality

`dir_strict_frozen` gives the strict inequality for `a=1+τb` for `τ\le τ_0`. The level inequality
(`level_slab`) asks for it for every `τ\in[0,1]` with a margin `κτ`. Replacing `b` by `τ_0b`
(a symbol again: the coefficients are multiplied by `τ_0`, `isSymbol_smul`) and `κ` by `κτ_0` gives
it for `τ\in(0,1]`. At `τ=0` both sides vanish since `λ=μ_k(K^3)` (`retKernel_lambda`), i.e.
`𝒥(1)=λ`. The access function of le:dir-access is concrete: `ψ(u)=\min(1,\max(0,u-v_s))` with
`v_s=v(b_0)/2`, `b_0=(π/2,0,0)` of normal velocity `v(b_0)=1/Ω(b_0)>0` (`access_choice`).
The trigonometric factors are cut to the summation set, where they are bounded (`strict_unit`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Real ContDiff

theorem pieceSmooth_smul {T1 : ℝ} {c : ℝ × ℝ → ℝ} (h : PieceSmooth T1 c) (r : ℝ) :
    PieceSmooth T1 (fun q => r*c q) :=
  ⟨continuous_const.mul h.1,contDiffOn_const.mul h.2.1,contDiffOn_const.mul h.2.2⟩

variable {ν : ℝ} (p : 0<ν)

include p in
/-- A wave of positive normal velocity and a concrete access function. -/
theorem access_choice : ∃ vs>0,∃ ψ : ℝ → ℝ,Continuous ψ ∧ (∀ u,0 ≤ ψ u) ∧ (∀ u ≤ vs,ψ u=0) ∧
    (∀ u,ψ u ≤ 1) ∧ ∃ b0 : SlabWave,0<ψ (nvel ν b0) := by
  set b0 : SlabWave := (((π/2:ℝ):WaveCircle),0,0)
  have hv : 0<nvel ν b0 := by
    have h1 : (fourier 1 (((π/2:ℝ):WaveCircle))).im=1 := by
      rw [fourier_coe_apply]
      have : (2*(π:ℂ)*Complex.I*((1:ℤ):ℂ)*((π/2:ℝ):ℂ)/((2*π:ℝ):ℂ))=((π/2:ℝ):ℂ)*Complex.I := by
        push_cast; field_simp
      rw [this,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two]
    unfold nvel
    rw [h1]
    exact div_pos one_pos (bare_frequency_pos p (0,b0))
  set vs := nvel ν b0/2
  refine ⟨vs,by positivity,fun u => min 1 (max 0 (u-vs)),
    continuous_const.min (continuous_const.max (continuous_id.sub continuous_const)),
    fun u => le_min zero_le_one (le_max_left _ _),fun u hu => ?_,fun u => min_le_left _ _,b0,?_⟩
  · have : max 0 (u-vs)=0 := max_eq_left (by linarith)
    show min 1 (max 0 (u-vs))=0
    rw [this,min_eq_right zero_le_one]
  · have h0 : 0<nvel ν b0-vs := by simp only [vs]; linarith
    exact lt_min one_pos (lt_max_of_lt_right h0)

set_option maxHeartbeats 4000000 in
include p in
/-- **le:dir-strict for `τ\in[0,1]`**, with a concrete symbol: the input `hT,hBT,hc,hbe,H` of
`level_slab`, together with the boundary values `1+κτ\le a(0)`, `a(T_0)\le1-κτ`. -/
theorem strict_unit {bm bp : ℝ} (hbm : 0<bm) (hbmp : bm ≤ bp) :
    ∃ T0>0,∃ T1 ∈ Set.Ioo 0 T0,∃ (ι : Type) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ)) (BT : ℝ)
      (c d : ι → ℝ × ℝ → ℝ),
      (∀ i,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k) ∧
      (∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT) ∧ (∀ i,i ∉ S → TE i=0 ∧ TO i=0) ∧
      (∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) ∧
      ∃ κ>0,κ ≤ 1 ∧ ∀ τ ∈ Set.Icc (0:ℝ) 1,
        let b : ℝ → ℝ → SlabWave → ℝ := fun t x k => ∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k))
        (∀ x k,Continuous fun t => 1+τ*b t x k) ∧
        (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+κ*τ ≤ 1+τ*b 0 x k) ∧ (∀ x,0 ≤ x → x ≤ 1 → ∀ k,1+τ*b T0 x k ≤ 1-κ*τ) ∧
        ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,HasDerivAt (fun s => 1+τ*b s x k) dt t ∧
          HasDerivAt (fun y => 1+τ*b t y k) dx x ∧ ∀ b' ∈ Set.Icc bm bp,
            -dt+(-nvel ν k)*dx+2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) k-loss208 ν k*(1+τ*b t x k)) ≤
              -(κ*τ) := by
  classical
  obtain ⟨vs,hvs,ψ,cψ,hψ0,hψs,hψb,b0,hb0⟩ := access_choice p
  obtain ⟨T0,hT0,T1,hT1,b,⟨ι,S,c,d,E,O,hEO,hcd,hbe⟩,τ0,hτ0,κ,hκ,main⟩ :=
    dir_strict_frozen p hbm hbmp hvs cψ hψ0 hψs hψb hb0
  set TE : ι → C(SlabWave,ℝ) := fun i => if i ∈ S then E i else 0
  set TO : ι → C(SlabWave,ℝ) := fun i => if i ∈ S then O i else 0
  set BT := ∑ i ∈ S,(‖E i‖+‖O i‖)
  have hBT0 : 0 ≤ BT := sum_nonneg fun i _ => by positivity
  refine ⟨T0,hT0,T1,hT1,ι,S,TE,TO,BT,fun i q => τ0*c i q,fun i q => τ0*d i q,fun i => ?_,fun i k => ?_,
    fun i hi => by simp only [TE,TO,if_neg hi,and_self],
    fun i => ⟨pieceSmooth_smul (hcd i).1 τ0,pieceSmooth_smul (hcd i).2 τ0⟩,min (κ*τ0) 1,lt_min (mul_pos hκ hτ0) one_pos,
    min_le_right _ _,?_⟩
  · by_cases hi : i ∈ S
    · simp only [TE,TO,if_pos hi]; exact hEO i
    · simp only [TE,TO,if_neg hi]
      exact ⟨trigAlg.zero_mem,trigAlg.zero_mem,fun k => rfl,fun k => by simp⟩
  · by_cases hi : i ∈ S
    · simp only [TE,TO,if_pos hi]
      have h1 : ‖E i‖+‖O i‖ ≤ BT := single_le_sum (f := fun i => ‖E i‖+‖O i‖) (fun i _ => by positivity) hi
      have a1 : |E i k| ≤ ‖E i‖ := by rw [← Real.norm_eq_abs]; exact (E i).norm_coe_le_norm k
      have a2 : |O i k| ≤ ‖O i‖ := by rw [← Real.norm_eq_abs]; exact (O i).norm_coe_le_norm k
      constructor <;> linarith [norm_nonneg (E i),norm_nonneg (O i)]
    · simp only [TE,TO,if_neg hi,ContinuousMap.zero_apply,abs_zero]; exact ⟨hBT0,hBT0⟩
  intro τ hτ
  have hb' : ∀ t x k,∑ i ∈ S,(τ0*c i (t,x)*(Om ν k^2*TE i k)+τ0*d i (t,x)*(Om ν k*TO i k))=τ0*b t x k := by
    intro t x k
    rw [hbe,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [TE,TO,if_pos hi]; ring
  simp only [hb']
  rcases hτ.1.eq_or_lt with h0|hpos
  · subst h0
    simp only [zero_mul,add_zero,mul_zero,le_refl,implies_true,true_and]
    refine ⟨fun x k => continuous_const,fun x _ _ k => by simp,fun t _ _ x _ _ k => ⟨0,0,hasDerivAt_const _ _,
      hasDerivAt_const _ _,fun b' _ => ?_⟩⟩
    rw [retJ_one,retKernel_lambda p]; simp
  · have hτ' : τ*τ0 ∈ Set.Ioc 0 τ0 := ⟨mul_pos hpos hτ0,by nlinarith [hτ.2]⟩
    obtain ⟨m1,m2,m3,m4⟩ := main (τ*τ0) hτ'
    have e : ∀ X : ℝ,τ*(τ0*X)=(τ*τ0)*X := fun X => by ring
    simp only [e]
    have hmn : min (κ*τ0) 1*τ ≤ κ*τ0*τ := mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
    refine ⟨m1,fun x h1 h2 k => ?_,fun x h1 h2 k => ?_,fun t ht htT x h1 h2 k => ?_⟩
    · have := m2 x h1 h2 k; nlinarith
    · have := m3 x h1 h2 k; nlinarith
    · obtain ⟨dt,dx,d1,d2,d3⟩ := m4 t ht htT x h1 h2 k
      exact ⟨dt,dx,d1,d2,fun b' hb => (d3 b' hb).trans (by nlinarith)⟩

end SlabHeat3D.EulerSum
