import SlabHeat3D.M4LegResolvent
import SlabHeat3D.M4ResCommute

/-!
# M4: the marked-leg fibre at one frequency (le:dir-face, third line)

On each fibre of the marked leg (the other labels fixed), `z_ξ=x+iy` solves
`(B_1+σ-iξ)z=f` with `f=F+iG`. For bounded `|ξ|` this is [leg_resolvent]; for large `|ξ|` the
paper's Neumann series: "the resolvent has exponential row and column sums at most `C/|ξ|`".
Here the second case is the identity `(σX+ξY)²+(σY-ξX)²=(σ²+ξ²)(X²+Y²)` together with the
weighted bound on `B_1` from the locality of `U`.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The depth-weighted squared norm of a one-leg real vector. -/
def wJ (b : ℝ) (X : J → ℝ) : ℝ := ∑ i : I,mwt b n i.1.val^2*(X (Sum.inl i)^2+X (Sum.inr i)^2)

/-- The face momentum of a one-leg real vector. -/
def fJ (X : J → ℝ) : ℝ := ∑ i : I,friction i*X (Sum.inr i)^2

theorem wJ_nonneg (b : ℝ) (X : J → ℝ) : 0 ≤ wJ b X := sum_nonneg fun _ _ => by positivity

theorem wJ_mono {b κ : ℝ} (hbk : b ≤ κ) (X : J → ℝ) : wJ κ X ≤ wJ b X :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mwt_pos _ _ _).le (mwt_anti hbk _ _) 2)
    (by positivity)

theorem ws_pair (b : ℝ) (x y : I → ℝ) :
    ws b (fun i => (x i:ℂ)+(y i:ℂ)*Complex.I)=∑ i : I,mwt b n i.1.val^2*(x i^2+y i^2) := by
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm,Complex.normSq_add_mul_I]

theorem wJ_eq (b : ℝ) (X Y : J → ℝ) :
    wJ b X+wJ b Y=ws b (fun i => (X (Sum.inl i):ℂ)+(Y (Sum.inl i):ℂ)*Complex.I)+
      ws b (fun i => (X (Sum.inr i):ℂ)+(Y (Sum.inr i):ℂ)*Complex.I) := by
  rw [ws_pair,ws_pair,wJ,wJ,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem friction_sum (g : I → ℝ) :
    ∑ i : I,friction i*g i=∑ x : Face M,g (0,x)+∑ x : Face M,g (Fin.last n,x) := by
  rw [Fintype.sum_prod_type]
  simp only [friction,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  rw [sum_comm (f := fun l x => if l=0 then g (l,x) else 0),
    sum_comm (f := fun l x => if l=Fin.last n then g (l,x) else 0)]
  simp [Finset.sum_ite_eq']

theorem face_layers_eq (X Y : J → ℝ) :
    lsq (layerC (fun i => (X (Sum.inr i):ℂ)+(Y (Sum.inr i):ℂ)*Complex.I) 0)+
      lsq (layerC (fun i => (X (Sum.inr i):ℂ)+(Y (Sum.inr i):ℂ)*Complex.I) n)=fJ X+fJ Y := by
  rw [fJ,fJ,← sum_add_distrib]
  have e : ∑ i : I,(friction i*X (Sum.inr i)^2+friction i*Y (Sum.inr i)^2)=
      ∑ i : I,friction i*(X (Sum.inr i)^2+Y (Sum.inr i)^2) := sum_congr rfl fun _ _ => by ring
  rw [e,friction_sum]
  simp only [lsq,layerC,Nat.zero_le,le_refl,dite_true]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;> rw [Complex.sq_norm,Complex.normSq_add_mul_I] <;> rfl

theorem cmv_pair (A : Matrix I I ℝ) (x y : I → ℝ) (i : I) :
    cmv A (fun k => (x k:ℂ)+(y k:ℂ)*Complex.I) i=((A *ᵥ x) i:ℂ)+((A *ᵥ y) i:ℂ)*Complex.I := by
  apply Complex.ext
  · rw [cmv_re]; simp
  · rw [cmv_im]; simp

/-- **The marked-leg fibre at bounded frequency.** For `ν,κ>0` and `R≥0` there are `b,η₀>0`
and `C` such that on every physical slab with `n≥2`: if `0≤σ≤1`, `|ξ|≤R`,
`3ε|v⋆-c|≤η₀`, and the real fibres solve `(B_1+σ)X+ξY=F`, `(B_1+σ)Y-ξX=G`, then
`wJ_κ(X)+wJ_κ(Y)≤C(fJ(X)+fJ(Y)+wJ_b(F)+wJ_b(G))`. -/
theorem fiber_low {ν : ℝ} (hν : 0<ν) {κ : ℝ} (hκ : 0<κ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b>0,∃ η₀>0,∃ C ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (c σ ξ : ℝ)
      (X Y F G : SlabCoord (Site n M) → ℝ),2 ≤ n → 0 ≤ σ → σ ≤ 1 → |ξ| ≤ R →
      (∀ i,|3*ε*(hartreeProfile n M hν zero_le_one hε hs i-c)| ≤ η₀) →
      (∀ k,((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ X) k+σ*X k+ξ*Y k=F k) →
      (∀ k,((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ Y) k+σ*Y k-ξ*X k=G k) →
      wJ κ X+wJ κ Y ≤ C*(fJ X+fJ Y+wJ b F+wJ b G) := by
  obtain ⟨b,hb,η₀,hη₀,C,hC,h⟩ := leg_resolvent hν hκ (1+R) (by linarith)
  refine ⟨b,hb,η₀,hη₀,C,hC,?_⟩
  intro n M _ ε hε hs c σ ξ X Y F G hn hσ0 hσ1 hξ hv hX hY
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hU : Uᵀ=U := root_symm hν zero_le_one hε hs
  set w : ℂ := (σ:ℂ)-(ξ:ℂ)*Complex.I
  have hw : ‖w‖ ≤ 1+R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hσ0]
    linarith
  have dX := driftTU_apply U hU X
  have dY := driftTU_apply U hU Y
  have key := h n M hε hs c w (fun i => (X (Sum.inl i):ℂ)+(Y (Sum.inl i):ℂ)*Complex.I)
    (fun i => (X (Sum.inr i):ℂ)+(Y (Sum.inr i):ℂ)*Complex.I)
    (fun i => (F (Sum.inl i):ℂ)+(G (Sum.inl i):ℂ)*Complex.I)
    (fun i => (F (Sum.inr i):ℂ)+(G (Sum.inr i):ℂ)*Complex.I) hn hw hv (fun i => ?_) (fun i => ?_)
  · rw [face_layers_eq] at key
    have e1 := wJ_eq κ X Y; have e2 := wJ_eq b F G
    rw [e1,show fJ X+fJ Y+wJ b F+wJ b G=fJ X+fJ Y+(wJ b F+wJ b G) by ring,e2,← add_assoc]
    exact key
  · show -cmv U (fun k => (X (Sum.inr k):ℂ)+(Y (Sum.inr k):ℂ)*Complex.I) i+
      w*((X (Sum.inl i):ℂ)+(Y (Sum.inl i):ℂ)*Complex.I)=(F (Sum.inl i):ℂ)+(G (Sum.inl i):ℂ)*Complex.I
    rw [cmv_pair]
    have h1 := hX (Sum.inl i); have h2 := hY (Sum.inl i)
    rw [congrFun dX.1 i] at h1; rw [congrFun dY.1 i] at h2
    have h1' : (F (Sum.inl i):ℂ)=-((U *ᵥ fun k => X (Sum.inr k)) i:ℂ)+σ*X (Sum.inl i)+ξ*Y (Sum.inl i) := by
      rw [← h1]; simp only [Pi.neg_apply]; push_cast; ring
    have h2' : (G (Sum.inl i):ℂ)=-((U *ᵥ fun k => Y (Sum.inr k)) i:ℂ)+σ*Y (Sum.inl i)-ξ*X (Sum.inl i) := by
      rw [← h2]; simp only [Pi.neg_apply]; push_cast; ring
    rw [h1',h2']; simp only [w]; ring_nf; rw [Complex.I_sq]; ring
  · show cmv U (fun k => (X (Sum.inl k):ℂ)+(Y (Sum.inl k):ℂ)*Complex.I) i-friction i*
      ((X (Sum.inr i):ℂ)+(Y (Sum.inr i):ℂ)*Complex.I)+w*((X (Sum.inr i):ℂ)+(Y (Sum.inr i):ℂ)*Complex.I)=
      (F (Sum.inr i):ℂ)+(G (Sum.inr i):ℂ)*Complex.I
    rw [cmv_pair]
    have h1 := hX (Sum.inr i); have h2 := hY (Sum.inr i)
    rw [congrFun dX.2 i] at h1; rw [congrFun dY.2 i] at h2
    have h1' : (F (Sum.inr i):ℂ)=((U *ᵥ fun k => X (Sum.inl k)) i:ℂ)-friction i*X (Sum.inr i)+σ*X (Sum.inr i)+
        ξ*Y (Sum.inr i) := by
      rw [← h1]; simp only [Pi.sub_apply]; push_cast; ring
    have h2' : (G (Sum.inr i):ℂ)=((U *ᵥ fun k => Y (Sum.inl k)) i:ℂ)-friction i*Y (Sum.inr i)+σ*Y (Sum.inr i)-
        ξ*X (Sum.inr i) := by
      rw [← h2]; simp only [Pi.sub_apply]; push_cast; ring
    rw [h1',h2']; simp only [w]; ring_nf; rw [Complex.I_sq]; ring

theorem wJ_sumJ (b : ℝ) (X : J → ℝ) : wJ b X=∑ c : J,mwt b n (EulerSum.jSite c).1.val^2*X c^2 := by
  rw [wJ,Fintype.sum_sum_type,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [EulerSum.jSite]; ring

/-- The real weighted squared norm on sites. -/
def wR (b : ℝ) (x : I → ℝ) : ℝ := ∑ i : I,mwt b n i.1.val^2*x i^2

theorem wR_nonneg (b : ℝ) (x : I → ℝ) : 0 ≤ wR b x := sum_nonneg fun _ _ => by positivity

theorem wR_local {A : Matrix I I ℝ} {t L b : ℝ} (ht : 0<t) (hL : 0 ≤ L)
    (hA : ∀ i k,|A i k| ≤ L*Real.exp (-t*slabDistance i k)) (hb : 0 ≤ b) (hbt : b ≤ t/2) (x : I → ℝ) :
    wR b (A *ᵥ x) ≤ (L*(2*(1+1/(t/2)))^3)^2*wR b x := by
  have h := ws_local ht hL hA hb le_rfl hbt (fun i => (x i:ℂ))
  have e1 : cmv A (fun i => (x i:ℂ))=fun i => ((A *ᵥ x) i:ℂ) := by
    funext i; have := cmv_pair A x 0 i
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero,Matrix.mulVec_zero] at this
    exact this
  have e2 (y : I → ℝ) : ws b (fun i => (y i:ℂ))=wR b y := by
    refine sum_congr rfl fun i _ => ?_; rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [e1,e2,e2] at h; exact h

theorem wJ_split (b : ℝ) (X : J → ℝ) : wJ b X=wR b (fun i => X (Sum.inl i))+wR b (fun i => X (Sum.inr i)) := by
  rw [wJ,wR,wR,← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

theorem wJ_sub_le (b : ℝ) (X V : J → ℝ) : wJ b (fun c => X c-V c) ≤ 2*wJ b X+2*wJ b V := by
  rw [wJ_sumJ,wJ_sumJ,wJ_sumJ,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  nlinarith [sq_nonneg (X c+V c),sq_nonneg (mwt b n (EulerSum.jSite c).1.val),
    mul_nonneg (sq_nonneg (mwt b n (EulerSum.jSite c).1.val)) (sq_nonneg (X c+V c))]

/-- **The marked-leg fibre at large frequency** (the Neumann series). There are `t>0` and
`S₁≥√8` such that on every physical slab, for `0≤β≤t/2`, `σ≥0` and `ξ²≥4S₁²`, the fibre
equations give `wJ_β(X)+wJ_β(Y)≤(4/ξ²)(wJ_β(F)+wJ_β(G))`. -/
theorem fiber_high {ν : ℝ} (hν : 0<ν) :
    ∃ t>0,∃ S₁ ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (β σ ξ : ℝ)
      (X Y F G : SlabCoord (Site n M) → ℝ),0 ≤ β → β ≤ t/2 → 0 ≤ σ → 4*S₁^2 ≤ ξ^2 →
      (∀ k,((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ X) k+σ*X k+ξ*Y k=F k) →
      (∀ k,((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ *ᵥ Y) k+σ*Y k-ξ*X k=G k) →
      wJ β X+wJ β Y ≤ 4/ξ^2*(wJ β F+wJ β G) := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set S := L*(2*(1+1/(t/2)))^3
  refine ⟨t,ht,Real.sqrt (3*S^2+8),Real.sqrt_nonneg _,?_⟩
  intro n M _ ε hε hs β σ ξ X Y F G hβ hβt hσ hξ hX hY
  have hUd i k := (hdec n M hε hs i k).1
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set B := (energyDriftMatrix U)ᵀ
  have hU : Uᵀ=U := root_symm hν zero_le_one hε hs
  have hS1 : Real.sqrt (3*S^2+8)^2=3*S^2+8 := Real.sq_sqrt (by positivity)
  rw [hS1] at hξ
  -- the weighted bound on `B_1`
  have hB : ∀ V : SlabCoord (Site n M) → ℝ,wJ β (B *ᵥ V) ≤ (3*S^2+8)*wJ β V := by
    intro V
    have d := driftTU_apply U hU V
    rw [wJ_split,wJ_split,d.1,d.2]
    have h1 : wR β (-(U *ᵥ fun i => V (Sum.inr i)))=wR β (U *ᵥ fun i => V (Sum.inr i)) := by
      simp [wR]
    have hl1 := wR_local ht hL.le hUd hβ hβt (fun i => V (Sum.inr i))
    have hl2 := wR_local ht hL.le hUd hβ hβt (fun i => V (Sum.inl i))
    have h2 : wR β ((U *ᵥ fun i => V (Sum.inl i))-fun i => friction i*V (Sum.inr i)) ≤
        2*wR β (U *ᵥ fun i => V (Sum.inl i))+2*(4*wR β (fun i => V (Sum.inr i))) := by
      rw [wR,wR,wR,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      have hf : friction i^2 ≤ 4 := by
        have := friction_abs_le i; nlinarith [abs_nonneg (friction i),sq_abs (friction i)]
      have hm := sq_nonneg (mwt β n i.1.val)
      set a := (U *ᵥ fun i => V (Sum.inl i)) i
      set q := V (Sum.inr i)
      have : (a-friction i*q)^2 ≤ 2*a^2+2*(4*q^2) := by
        nlinarith [sq_nonneg (a+friction i*q),mul_le_mul_of_nonneg_right hf (sq_nonneg q)]
      nlinarith [mul_le_mul_of_nonneg_left this hm]
    rw [h1]
    have hp := wR_nonneg β (fun i => V (Sum.inr i)); have hq := wR_nonneg β (fun i => V (Sum.inl i))
    have hS2 : 0 ≤ S^2 := sq_nonneg S
    have e1 : (L*(2*(1+1/(t/2)))^3)^2=S^2 := rfl
    rw [e1] at hl1 hl2
    nlinarith [mul_nonneg hS2 hp,mul_nonneg hS2 hq]
  -- the pointwise identity
  have hid : (σ^2+ξ^2)*(wJ β X+wJ β Y)=wJ β (fun c => F c-(B *ᵥ X) c)+wJ β (fun c => G c-(B *ᵥ Y) c) := by
    rw [wJ_sumJ,wJ_sumJ,wJ_sumJ,wJ_sumJ,← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← hX c,← hY c]; ring
  have hFX := wJ_sub_le β F (B *ᵥ X)
  have hGY := wJ_sub_le β G (B *ᵥ Y)
  have hBX := hB X; have hBY := hB Y
  have hXY : 0 ≤ wJ β X+wJ β Y := add_nonneg (wJ_nonneg _ _) (wJ_nonneg _ _)
  have hS0 := sq_nonneg S
  have hξ0 : 0<ξ^2 := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hξ0]
  have hσ2 : 0 ≤ σ^2*(wJ β X+wJ β Y) := mul_nonneg (sq_nonneg σ) hXY
  have hm := mul_le_mul_of_nonneg_right hξ hXY
  set K := 3*S^2+8
  set w := wJ β X+wJ β Y
  have : (σ^2+ξ^2)*w ≤ 2*wJ β F+2*wJ β G+2*K*w := by
    rw [hid]; simp only [w]; linarith
  nlinarith

end
end SlabHeat3D
