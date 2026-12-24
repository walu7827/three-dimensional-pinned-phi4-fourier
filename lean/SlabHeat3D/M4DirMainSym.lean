import SlabHeat3D.M4Ret2Refl

/-!
# M4, pr:dir-energy: the one-leg main symbol

The main term of the energy on one leg is the quantization of the product symbol
`τ([sv∂_xb]-[∂_tb])+2b_0(6\sum_{\vec r}φφφ\,\mathrm{jLim}-[λ(1+τb)])` (`symRD_quant`, `ret2_concrete`,
`ret_weight_leg`). At `(s,k)` every factor reads `b` at `q=-sk` (`gB_aB_q`, `jLim_tri_false`,
`gW_false`), with `sv(k)=-v(q)` and `λ(k)=λ(q)` (`loss_neg`, from `JS_neg`). So pointwise for
`x∈[0,1]` the main symbol is the left side of le:dir-strict at `q` for `a=1+τb`, and
`dir_strict_frozen` bounds it by `-κτ` (`main_symbol_pt`).
-/

namespace SlabHeat3D
open Finset EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν : ℝ} (p : 0<ν)

theorem nvel_neg (k : SlabWave) : nvel ν (-k)=-nvel ν k := by
  have e : bareFrequency ν (0,-k)=bareFrequency ν (0,k) := om_negk k
  have f : (fourier 1 (-k).1).im=-(fourier 1 k.1).im := by
    rw [Prod.fst_neg,fourier_apply,fourier_apply,smul_neg,AddCircle.toCircle_neg,Circle.coe_inv,
      Complex.inv_im]
    have := Circle.normSq_coe (AddCircle.toCircle ((1:ℤ) • k.1))
    rw [this,div_one]
  simp only [nvel,e,f,neg_div]

include p in
/-- **`λ` is even**: `λ(-k)=λ(k)`. -/
theorem loss_neg (k : SlabWave) : loss208 ν (-k)=loss208 ν k := by
  set g1 : Fin 3 → Bool → SlabWave → ℝ := fun _ _ _ => 1
  have w : WtOK ν g1 1 := ⟨zero_le_one,fun _ _ => continuous_const,fun _ _ _ => by simp [g1],
    fun b => legDecay_one p b⟩
  have h : ∀ q,(JS ν g1 q).re=loss208 ν q := fun q => by
    rw [JS_retJ3 p w (fun _ _ => 1) (fun _ _ _ => rfl),← retKernel_lambda p]
    exact retJ_one (retKernel p) q
  rw [← h,← h,JS_neg]

variable {ι : Type}

theorem gB_aB_sum (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (t x : ℝ) (TE TO : ι → SlabWave → ℝ) (s : Bool)
    (k : SlabWave) :
    ∑ q,gB S c d t q x*aB ν S TE TO q s k=∑ i ∈ S,(clampF (fun x => c i (t,x)) x*(om ν k^2*TE i k)+
      clampF (fun x => d i (t,x)) x*(-(waveSign s*om ν k*TO i k))) := by
  rw [Fintype.sum_prod_type,← Finset.sum_coe_sort S]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [gB,aB,one_mul,if_true,Bool.false_eq_true,if_false]
  ring

/-- Both sheets read the symbol at `q=-sk`. -/
theorem gB_aB_q (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 2)
    {TE TO : ι → SlabWave → ℝ} (hTE : ∀ i k,TE i (-k)=TE i k) (hTO : ∀ i k,TO i (-k)=-TO i k) (s : Bool)
    (k : SlabWave) :
    ∑ q,gB S c d t q x*aB ν S TE TO q s k=∑ i ∈ S,(c i (t,x)*(Om ν (-sgnW s k)^2*TE i (-sgnW s k))+
      d i (t,x)*(Om ν (-sgnW s k)*TO i (-sgnW s k))) := by
  rw [gB_aB_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [clampF_eq _ hx,clampF_eq _ hx]
  have e : om ν (-k)=om ν k := om_negk k
  cases s
  · simp only [sgnW,Bool.false_eq_true,if_false,neg_neg,waveSign]; ring
  · simp only [sgnW,if_true,waveSign,Om]
    rw [show bareFrequency ν (0,-k)=om ν (-k) from rfl,e,hTE,hTO]; ring

set_option maxHeartbeats 4000000 in
/-- **The one-leg main symbol is strict** (pointwise, for `x∈[0,1]`). -/
theorem main_symbol_pt (S : Finset ι) {c d : ι → ℝ × ℝ → ℝ} {TE TO : ι → SlabWave → ℝ}
    (hTE : ∀ i k,TE i (-k)=TE i k) (hTO : ∀ i k,TO i (-k)=-TO i k) {T1 : ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k))) {Gw : ℝ}
    (w : ∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),WtOK ν (fun l => gW ν S TE TO (r l)) Gw)
    (hg : ∀ r s k,gW ν S TE TO r (!s) (-k)=gW ν S TE TO r s k)
    {τ κ b' t x : ℝ} (ht : t ≠ T1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s : Bool) (k : SlabWave)
    (H : ∃ dt dx,HasDerivAt (fun u => 1+τ*b u x (-sgnW s k)) dt t ∧
      HasDerivAt (fun y => 1+τ*b t y (-sgnW s k)) dx x ∧
      -dt+(-nvel ν (-sgnW s k))*dx+2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) (-sgnW s k)-
        loss208 ν (-sgnW s k)*(1+τ*b t x (-sgnW s k))) ≤ -(κ*τ)) :
    τ*(∑ q,gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t q x*
          (waveSign s*nvel ν k*aB ν S TE TO q s k)-
        ∑ q,gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t q x*aB ν S TE TO q s k)+
      2*b'*(∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
          (phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
            (6*jLim ν (fun l => gW ν S TE TO (r l)) s k)-
        ∑ q : Unit ⊕ ({i // i ∈ S} × Bool),Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t) q x*
          (Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) q s k*loss208 ν k)) ≤
      -(κ*τ) := by
  set q := -sgnW s k with hq
  have hx : x ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith,by linarith⟩
  obtain ⟨dt,dx,hdt,hdx,H⟩ := H
  have bt : (fun u => 1+τ*b u x q)=fun u => 1+τ*∑ i ∈ S,(c i (u,x)*(Om ν q^2*TE i q)+d i (u,x)*(Om ν q*TO i q)) :=
    funext fun u => by rw [hbe]
  have bx : (fun y => 1+τ*b t y q)=fun y => 1+τ*∑ i ∈ S,(c i (t,y)*(Om ν q^2*TE i q)+d i (t,y)*(Om ν q*TO i q)) :=
    funext fun y => by rw [hbe]
  have Dt : HasDerivAt (fun u => 1+τ*b u x q)
      (τ*∑ i ∈ S,(cT T1 (c i) (t,x)*(Om ν q^2*TE i q)+cT T1 (d i) (t,x)*(Om ν q*TO i q))) t := by
    rw [bt]
    exact ((HasDerivAt.fun_sum fun i _ => ((cT_deriv (hc i).1 ht x).mul_const _).add
      ((cT_deriv (hc i).2 ht x).mul_const _)).const_mul τ).const_add 1
  have Dx : HasDerivAt (fun y => 1+τ*b t y q)
      (τ*∑ i ∈ S,(cX (c i) t x*(Om ν q^2*TE i q)+cX (d i) t x*(Om ν q*TO i q))) x := by
    rw [bx]
    exact ((HasDerivAt.fun_sum fun i _ => ((((piece_slice (hc i).1 0).1 t x).1.mul_const _).add
      (((piece_slice (hc i).2 0).1 t x).1.mul_const _))).const_mul τ).const_add 1
  have e1 := hdt.unique Dt; have e2 := hdx.unique Dx
  subst e1 e2
  -- the transport readout
  have eX : ∑ q,gB S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t q x*
      (waveSign s*nvel ν k*aB ν S TE TO q s k)=-nvel ν q*∑ i ∈ S,(cX (c i) t x*(Om ν q^2*TE i q)+
        cX (d i) t x*(Om ν q*TO i q)) := by
    have : waveSign s*nvel ν k=-nvel ν q := by
      cases s
      · simp [hq,sgnW,waveSign]
      · simp [hq,sgnW,waveSign,nvel_neg]
    have e0 := gB_aB_q (ν:=ν) S (fun i q => cX (c i) q.1 q.2) (fun i q => cX (d i) q.1 q.2) t hx hTE hTO s k
    rw [← hq] at e0
    rw [← this,← e0,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have eT := gB_aB_q (ν:=ν) S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t hx hTE hTO s k
  rw [← hq] at eT
  -- the second line
  have eJ : ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      (phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
        (6*jLim ν (fun l => gW ν S TE TO (r l)) s k)=retJ (retKernel p) (fun k => 1+τ*b t x k) q := by
    have := jLim_tri_false p w hg (fun r => phiW τ S c d t r x) s k
    have ea : (fun y => ∑ r,phiW τ S c d t r x*gW ν S TE TO r false y)=fun k => 1+τ*b t x k := by
      funext y
      rw [gW_false,hbe]
      congr 2
      refine sum_congr rfl fun i _ => ?_
      rw [clampF_eq _ hx,clampF_eq _ hx]
    rw [ea] at this
    rw [show ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      (phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
        (6*jLim ν (fun l => gW ν S TE TO (r l)) s k)=6*∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),
          phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x*
            jLim ν (fun l => gW ν S TE TO (r l)) s k by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,this]
    ring
  -- the first line
  have eL : ∑ q : Unit ⊕ ({i // i ∈ S} × Bool),Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t) q x*
      (Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) q s k*loss208 ν k)=
      loss208 ν q*(1+τ*b t x q) := by
    have hl : loss208 ν k=loss208 ν q := by
      cases s
      · simp [hq,sgnW]
      · simp [hq,sgnW,loss_neg p]
    rw [Fintype.sum_sum_type,Fintype.sum_unique]
    simp only [Sum.elim_inl,Sum.elim_inr]
    have e0 := gB_aB_q (ν:=ν) S c d t hx hTE hTO s k
    rw [← hq] at e0
    rw [hbe,← e0,hl,mul_sum]
    have : ∑ i : {i // i ∈ S} × Bool,gB S c d t i x*(τ*aB ν S TE TO i s k*loss208 ν q)=
        loss208 ν q*∑ i : {i // i ∈ S} × Bool,τ*(gB S c d t i x*aB ν S TE TO i s k) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  rw [eX,eT,eJ,eL]
  linarith

end
end SlabHeat3D
