import SlabHeat3D.M4LegMode
import SlabHeat3D.M4DirRiseSlab

/-!
# M4: the one-leg resolvent at bounded frequency (le:dir-face, third line)

directional.tex, proof of le:dir-face: "For `|ξ|≤R` eliminate `m_1`:
`(K_H-ξ²-iξΓ)p=iξf_p-f_m`, `m_1=f_p+(Γ-iξ)p`." Here `w=σ-iξ` (the shift `σ` of
[freq_isometry]), the energy coordinates are `y=(m,p)`, `B_1(m,p)=(-Up,Um-Γp)` and `m_1=Um`.
The momentum is paid by [leg_p]; the position goes back through `U^{-1}`, which, like `U`, is
exponentially local (`roots_decay215`), so it moves depth weights at a bounded cost.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- A real matrix acting on complex vectors. -/
def cmv (A : Matrix I I ℝ) (z : I → ℂ) : I → ℂ := fun i => ∑ k,(A i k:ℂ)*z k

theorem cmv_mul (A B : Matrix I I ℝ) (z : I → ℂ) : cmv (A*B) z=cmv A (cmv B z) := by
  funext i; simp only [cmv,mul_apply]; push_cast
  simp only [sum_mul,mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem cmv_sub (A : Matrix I I ℝ) (z u : I → ℂ) : cmv A (z-u)=cmv A z-cmv A u := by
  funext i; simp only [cmv,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem cmv_smul (A : Matrix I I ℝ) (c : ℂ) (z : I → ℂ) : cmv A (c•z)=c•cmv A z := by
  funext i; simp only [cmv,Pi.smul_apply,smul_eq_mul,mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- The depth-weighted squared norm on the slab. -/
def ws (b : ℝ) (z : I → ℂ) : ℝ := ∑ i : I,mwt b n i.1.val^2*‖z i‖^2

theorem ws_nonneg (b : ℝ) (z : I → ℂ) : 0 ≤ ws b z := sum_nonneg fun _ _ => by positivity

/-- **Moving a depth weight through an exponentially local matrix.** If `|A_{ik}|≤Le^{-t·dist}`
and `0≤b'≤b`, `b'≤t/2`, then `ws_b(Az)≤S²ws_{b'}(z)` with `S=L(2(1+2/t))³`. -/
theorem ws_local {A : Matrix I I ℝ} {t L b b' : ℝ} (ht : 0<t) (hL : 0 ≤ L)
    (hA : ∀ i k,|A i k| ≤ L*Real.exp (-t*slabDistance i k)) (hb' : 0 ≤ b') (hbb : b' ≤ b) (hbt : b' ≤ t/2)
    (z : I → ℂ) : ws b (cmv A z) ≤ (L*(2*(1+1/(t/2)))^3)^2*ws b' z := by
  set S := L*(2*(1+1/(t/2)))^3
  have ht2 : 0<t/2 := by linarith
  set ω : ℝ → I → ℝ := fun c i => mwt c n i.1.val
  have hω (c : ℝ) (i : I) : 0<ω c i := mwt_pos _ _ _
  let B : I → I → ℝ := fun k i => ω b i*|A i k|/ω b' k
  let K : I → I → ℝ := fun k i => L*Real.exp (-(t/2)*slabDistance k i)
  have hsym (i k : I) : slabDistance i k=slabDistance k i := by unfold slabDistance; rw [slab_steps_symm]
  have hBK : ∀ k i,|B k i| ≤ K k i := by
    intro k i
    simp only [B,K]
    rw [abs_div,abs_mul,abs_abs,abs_of_pos (hω b i),abs_of_pos (hω b' k),div_le_iff₀ (hω b' k)]
    have hd := endDepth_lip k i
    have hdist := slab_distance_nonneg i k
    have hi0 : (0:ℝ) ≤ endDepth i.1 := Nat.cast_nonneg _
    simp only [ω,mwt]
    have e1 : (mdepth n i.1.val:ℝ)=endDepth i.1 := rfl
    have e2 : (mdepth n k.1.val:ℝ)=endDepth k.1 := rfl
    rw [e1,e2]
    calc Real.exp (-b*(endDepth i.1:ℝ))*|A i k| ≤ Real.exp (-b*(endDepth i.1:ℝ))*(L*Real.exp (-t*slabDistance i k)) :=
          mul_le_mul_of_nonneg_left (hA i k) (Real.exp_pos _).le
      _ = L*Real.exp (-b*(endDepth i.1:ℝ)-t*slabDistance i k) := by
          rw [sub_eq_add_neg,Real.exp_add,← neg_mul]; ring
      _ ≤ L*Real.exp (-(t/2)*slabDistance k i+-b'*(endDepth k.1:ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL
          rw [hsym]
          have hdist' := slab_distance_nonneg k i
          nlinarith [mul_le_mul_of_nonneg_left hd hb',mul_nonneg (sub_nonneg.mpr hbb) hi0,
            mul_nonneg (by linarith : (0:ℝ) ≤ t/2-b') hdist']
      _ = _ := by rw [Real.exp_add]; ring
  have h1 : ∀ i,∑ k,K k i ≤ S := by
    intro i; simp only [K]; rw [← mul_sum]
    simp_rw [hsym _ i]
    exact mul_le_mul_of_nonneg_left (slab_exponential_sum i ht2) hL
  have h2 : ∀ k,∑ i,K k i ≤ S := by
    intro k; simp only [K]; rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (slab_exponential_sum k ht2) hL
  have hS := schur_test (S := S) B K (by positivity) hBK h1 h2 (fun k => ω b' k*‖z k‖)
  have hpt (i : I) : (ω b i*‖cmv A z i‖)^2 ≤ (∑ k,B k i*(ω b' k*‖z k‖))^2 := by
    refine pow_le_pow_left₀ (by have := hω b i; positivity) ?_ 2
    have : ω b i*‖cmv A z i‖ ≤ ω b i*∑ k,(|A i k|)*‖z k‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))) (hω b i).le
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine this.trans (le_of_eq ?_)
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
    simp only [B]; field_simp [(hω b' k).ne']
  calc ws b (cmv A z)=∑ i,(ω b i*‖cmv A z i‖)^2 := sum_congr rfl fun i _ => by simp only [ω]; ring
    _ ≤ ∑ i,(∑ k,B k i*(ω b' k*‖z k‖))^2 := sum_le_sum fun i _ => hpt i
    _ ≤ S^2*∑ k,(ω b' k*‖z k‖)^2 := hS
    _ = S^2*ws b' z := by congr 1; exact sum_congr rfl fun k _ => by simp only [ω]; ring

/-- The layer `l` of a complex field, as a function of `l∈ℕ`. -/
def layerC (z : I → ℂ) (l : ℕ) : Face M → ℂ := fun x => if h : l ≤ n then z (⟨l,by omega⟩,x) else 0

theorem ws_layers (b : ℝ) (z : I → ℂ) :
    ws b z=∑ l ∈ range (n+1),mwt b n l^2*lsq (layerC z l) := by
  rw [ws,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range (fun l => mwt b n l^2*lsq (layerC z l))]
  refine sum_congr rfl fun a _ => ?_
  rw [lsq,mul_sum]; refine sum_congr rfl fun x _ => ?_
  simp [layerC,a.isLt.le,Nat.lt_succ_iff.mp a.isLt]

theorem cmv_re (A : Matrix I I ℝ) (z : I → ℂ) (i : I) : (cmv A z i).re=(A *ᵥ fun k => (z k).re) i := by
  simp [cmv,mulVec,dotProduct,Complex.mul_re]

theorem cmv_im (A : Matrix I I ℝ) (z : I → ℂ) (i : I) : (cmv A z i).im=(A *ᵥ fun k => (z k).im) i := by
  simp [cmv,mulVec,dotProduct,Complex.mul_im]

/-- **The Hartree stiffness on complex vectors.** -/
theorem cmv_hartree (ν ε : ℝ) (v : Field n M) (z : I → ℂ) (a : Fin (n+1)) (x : Face M) :
    cmv (hartreeMatrix ν 1 ε v) z (a,x)=((ν^2+3*ε*v (a,x):ℝ):ℂ)*z (a,x)+
      ((∑ j : Fin n,(((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0):ℝ):ℂ)*
        (z (j.succ,x)-z (j.castSucc,x)))+transOp (fun y => z (a,y)) x) := by
  apply Complex.ext
  · rw [cmv_re,hartree_apply]
    simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.re_sum,Complex.sub_re,transOp]
    simp; ring
  · rw [cmv_im,hartree_apply]
    simp only [Complex.add_im,Complex.im_ofReal_mul,Complex.im_sum,Complex.sub_im,transOp]
    simp; ring

theorem nsum_eval (F : ℕ → ℂ) (a n : ℕ) :
    ∑ j ∈ range n,((if j+1=a then (1:ℂ) else 0)-(if j=a then 1 else 0))*(F (j+1)-F j)=
      (if 1 ≤ a ∧ a ≤ n then F a-F (a-1) else 0)-(if a<n then F (a+1)-F a else 0) := by
  simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul]
  congr 1
  · rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp
    · obtain ⟨k,rfl⟩ : ∃ k,a=k+1 := ⟨a-1,by omega⟩
      simp only [Nat.add_right_cancel_iff]
      rw [sum_ite_eq']
      simp only [mem_range,Nat.add_sub_cancel]
      by_cases hk : k<n
      · rw [if_pos hk,if_pos ⟨by omega,by omega⟩]
      · rw [if_neg hk,if_neg (by omega)]
  · rw [sum_ite_eq']; simp only [mem_range]

/-- **The Hartree stiffness, layer form.** -/
theorem cmv_hartree_layer (ν ε : ℝ) (v : Field n M) (z : I → ℂ) {a : ℕ} (ha : a ≤ n) (x : Face M) :
    cmv (hartreeMatrix ν 1 ε v) z (⟨a,by omega⟩,x)=((ν^2+3*ε*v (⟨a,by omega⟩,x):ℝ):ℂ)*layerC z a x+
      (((if 1 ≤ a ∧ a ≤ n then layerC z a x-layerC z (a-1) x else 0)-
        (if a<n then layerC z (a+1) x-layerC z a x else 0))+transOp (layerC z a) x) := by
  rw [cmv_hartree]
  have hz : z (⟨a,by omega⟩,x)=layerC z a x := by simp [layerC,ha]
  have ht : (fun y => z (⟨a,by omega⟩,y))=layerC z a := by funext y; simp [layerC,ha]
  rw [hz,ht,← nsum_eval (fun l => layerC z l x) a n]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun j => ((if j+1=a then (1:ℂ) else 0)-(if j=a then 1 else 0))*
    (layerC z (j+1) x-layerC z j x)) n]
  refine sum_congr rfl fun j _ => ?_
  simp only [Complex.ofReal_sub,apply_ite (fun r : ℝ => (r:ℂ)),Complex.ofReal_one,Complex.ofReal_zero]
  have e1 : (j.succ=(⟨a,by omega⟩:Fin (n+1)))↔(j.val+1=a) := by rw [Fin.ext_iff]; simp
  have e2 : (j.castSucc=(⟨a,by omega⟩:Fin (n+1)))↔(j.val=a) := by rw [Fin.ext_iff]; simp
  simp only [e1,e2]
  congr 1
  have h1 : z (j.succ,x)=layerC z (j.val+1) x := by simp [layerC,Nat.succ_le_of_lt j.isLt]; rfl
  have h2 : z (j.castSucc,x)=layerC z j.val x := by simp [layerC,j.isLt.le]; rfl
  rw [h1,h2]

theorem cmv_one (z : I → ℂ) : cmv (1:Matrix I I ℝ) z=z := by
  funext i; simp [cmv,Matrix.one_apply,apply_ite (fun r : ℝ => (r:ℂ)),ite_mul]

theorem ws_le_of_pt {b c : ℝ} {f g : I → ℂ} (hc : 0 ≤ c) (h : ∀ i,‖f i‖ ≤ c*‖g i‖) : ws b f ≤ c^2*ws b g := by
  rw [ws,ws,mul_sum]; refine sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  rw [mul_pow] at this; nlinarith [sq_nonneg (mwt b n i.1.val)]

theorem ws_add_le (b : ℝ) (f g : I → ℂ) : ws b (fun i => f i+g i) ≤ 2*ws b f+2*ws b g := by
  rw [ws,ws,ws,mul_sum,mul_sum,← sum_add_distrib]; refine sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2
  nlinarith [sq_nonneg (mwt b n i.1.val),sq_nonneg (‖f i‖-‖g i‖),
    mul_nonneg (sq_nonneg (mwt b n i.1.val)) (sq_nonneg (‖f i‖-‖g i‖))]

theorem ws_mono {b κ : ℝ} (hbk : b ≤ κ) (f : I → ℂ) : ws κ f ≤ ws b f :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mwt_pos _ _ _).le (mwt_anti hbk _ _) 2)
    (sq_nonneg _)

theorem friction_inner {a : ℕ} (h1 : 1 ≤ a) (h2 : a+1 ≤ n) (x : Face M) :
    friction ((⟨a,by omega⟩:Fin (n+1)),x)=0 := by
  unfold friction; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> omega

theorem friction_zero (hn : 1 ≤ n) (x : Face M) : friction ((⟨0,by omega⟩:Fin (n+1)),x)=1 := by
  unfold friction; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> omega

theorem friction_last (hn : 1 ≤ n) (x : Face M) : friction ((⟨n,by omega⟩:Fin (n+1)),x)=1 := by
  unfold friction; split_ifs with h1 h2 <;> simp_all [Fin.ext_iff] <;> omega

set_option maxHeartbeats 1000000 in
/-- **The one-leg resolvent at bounded frequency** (le:dir-face, third line). Fix `ν>0`, `κ>0`
and a frequency bound `W`. There are `b>0`, `η₀>0` and `C` such that on every physical slab with
`n≥2`, for `|w|≤W` and `3ε|v⋆-c|≤η₀`: if the complex one-leg vector `y=(m,p)` solves
`(B_1+w)y=s`, i.e. `-Up+wm=s_m` and `Um-Γp+wp=s_p`, then
`ws_κ(m)+ws_κ(p)≤C(‖p_0‖²+‖p_n‖²+ws_b(s_m)+ws_b(s_p))`, with `p_0,p_n` the face momenta. -/
theorem leg_resolvent {ν : ℝ} (hν : 0<ν) {κ : ℝ} (hκ : 0<κ) (W : ℝ) (hW : 0 ≤ W) :
    ∃ b>0,∃ η₀>0,∃ C ≥ 0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 ≤ ε) (hs : 3*ε<ν^4) (c : ℝ) (w : ℂ)
      (ym yp sm sp : Site n M → ℂ),2 ≤ n → ‖w‖ ≤ W →
      (∀ i,|3*ε*(hartreeProfile n M hν zero_le_one hε hs i-c)| ≤ η₀) →
      (∀ i,-cmv (hartreeEnergyRoot n M hν zero_le_one hε hs) yp i+w*ym i=sm i) →
      (∀ i,cmv (hartreeEnergyRoot n M hν zero_le_one hε hs) ym i-friction i*yp i+w*yp i=sp i) →
      ws κ ym+ws κ yp ≤ C*(lsq (layerC yp 0)+lsq (layerC yp n)+ws b sm+ws b sp) := by
  obtain ⟨t,ht,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set κ1 := min κ (t/2)
  have hκ1 : 0<κ1 := lt_min hκ (by linarith)
  obtain ⟨b,hb,hbk,η₀,hη₀,C0,hC0,hleg⟩ := leg_p hκ1
  set S := L*(2*(1+1/(t/2)))^3
  set A := 2*ν^2+W^2+W+1
  set C1 := C0*(1+A^2)*(1+2*W^2+2*S^2)
  have hS : 0 ≤ S := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨b,hb,η₀,hη₀,C1+S^2*(2+2*(W+2)^2*C1),by positivity,?_⟩
  intro n M _ ε hε hs c w ym yp sm sp hn hw hv hm hp
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set v := hartreeProfile n M hν zero_le_one hε hs
  have hU i k := (hdec n M hε hs i k).1
  have hUi i k := (hdec n M hε hs i k).2
  have hbt : b ≤ t/2 := hbk.trans (min_le_right _ _)
  -- `|ν²+3εv|≤2ν²`
  have hc : ∀ i,|ν^2+3*ε*v i| ≤ 2*ν^2 := by
    intro i
    obtain ⟨h0,h1⟩ := (physical_hartree_self_consistent (n:=n) (M:=M) hν zero_le_one hε hs).1 i
    have hν2 : 0<ν^2 := by positivity
    have : 3*ε*v i ≤ 3*ε*(1/ν^2) := by gcongr
    have : 3*ε*(1/ν^2) ≤ ν^2 := by rw [mul_one_div,div_le_iff₀ hν2]; nlinarith
    rw [abs_of_nonneg (by positivity)]; linarith
  -- eliminate the position
  set m1 : Site n M → ℂ := fun i => sp i-(w-friction i)*yp i
  have hm1 : cmv U ym=m1 := by funext i; simp only [m1]; rw [← hp i]; ring
  have hUp : cmv U yp=fun i => w*ym i-sm i := by funext i; rw [← hm i]; ring
  set T : Site n M → ℂ := fun i => w*sp i-cmv U sm i
  have hK : ∀ i,cmv (hartreeMatrix ν 1 ε v) yp i+w*(w-friction i)*yp i=T i := by
    intro i
    have e : hartreeMatrix ν 1 ε v=U*U := (physical_energy_root_square hν zero_le_one hε hs).symm
    rw [e,cmv_mul,hUp]
    have : cmv U (fun i => w*ym i-sm i)=fun i => w*m1 i-cmv U sm i := by
      have h1 : (fun i => w*ym i-sm i)=w•ym-sm := by funext i; simp
      rw [h1,cmv_sub,cmv_smul,hm1]; funext i; simp
    rw [this]; simp only [m1,T]; ring
  -- the layer equations
  set P := layerC yp
  set Tl := layerC T
  set V : ℕ → ℝ := fun l => if h : l ≤ n then v (⟨l,by omega⟩,0) else c
  have hV : ∀ (l : ℕ) (hl : l ≤ n) (x : Face M),v (⟨l,by omega⟩,x)=V l := by
    intro l hl x; simp only [V,dif_pos hl]
    exact physical_hartree_constant_on_layer hν zero_le_one hε hs _ x 0
  have hVe : ∀ l,|3*ε*(V l-c)| ≤ η₀ := by
    intro l; simp only [V]; split_ifs
    · exact hv _
    · simp; exact hη₀.le
  have hrow : ∀ (l : ℕ) (hl : l ≤ n) (x : Face M),cmv (hartreeMatrix ν 1 ε v) yp (⟨l,by omega⟩,x)+
      w*(w-friction ((⟨l,by omega⟩:Fin (n+1)),x))*P l x=Tl l x := by
    intro l hl x
    have h := hK (⟨l,by omega⟩,x)
    have e1 : yp (⟨l,by omega⟩,x)=P l x := by simp [P,layerC,hl]
    have e2 : T (⟨l,by omega⟩,x)=Tl l x := by simp [Tl,layerC,hl]
    rw [e1,e2] at h; exact h
  have hint : ∀ l,1 ≤ l → l+1 ≤ n → ∀ x,((ν^2+3*ε*V l:ℝ)+w^2)*P l x+(2*P l x-P (l+1) x-P (l-1) x)+
      transOp (P l) x=Tl l x := by
    intro l h1 h2 x
    have h := hrow l (by omega) x
    rw [cmv_hartree_layer ν ε v yp (by omega) x,friction_inner h1 h2,hV l (by omega) x,
      if_pos ⟨h1,by omega⟩,if_pos (by omega)] at h
    rw [← h]; push_cast; ring
  have h0 : ∀ x,((ν^2+3*ε*V 0:ℝ)+w^2-w)*P 0 x+(P 0 x-P 1 x)+transOp (P 0) x=Tl 0 x := by
    intro x
    have h := hrow 0 (by omega) x
    rw [cmv_hartree_layer ν ε v yp (by omega) x,friction_zero (by omega) x,hV 0 (by omega) x,
      if_neg (by omega),if_pos (by omega)] at h
    rw [← h]; push_cast; ring
  have hN : ∀ x,((ν^2+3*ε*V n:ℝ)+w^2-w)*P n x+(P n x-P (n-1) x)+transOp (P n) x=Tl n x := by
    intro x
    have h := hrow n le_rfl x
    rw [cmv_hartree_layer ν ε v yp le_rfl x,friction_last (by omega) x,hV n le_rfl x,
      if_pos ⟨by omega,le_rfl⟩,if_neg (by omega)] at h
    rw [← h]; push_cast; ring
  have hA : ∀ l ≤ n,‖((ν^2+3*ε*V l:ℝ):ℂ)+w^2-w+1‖ ≤ A := by
    intro l hl
    have h1 : |ν^2+3*ε*V l| ≤ 2*ν^2 := by rw [← hV l hl 0]; exact hc _
    calc _ ≤ ‖((ν^2+3*ε*V l:ℝ):ℂ)‖+‖w‖^2+‖w‖+1 := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add le_rfl (by rw [norm_pow]))) le_rfl)) (by simp))
      _ ≤ A := by
          rw [Complex.norm_real,Real.norm_eq_abs]
          have := pow_le_pow_left₀ (norm_nonneg w) hw 2
          simp only [A]; linarith
  have hlegp := hleg M n P Tl V c ν ε A w hn hVe hint h0 hN (hA 0 (by omega)) (hA n le_rfl)
  rw [← ws_layers,← ws_layers] at hlegp
  -- the source of the momentum equation
  have hT : ws b T ≤ 2*W^2*ws b sp+2*S^2*ws b sm := by
    have e : T=fun i => w*sp i+(-cmv U sm i) := by funext i; simp only [T]; ring
    rw [e]
    have h1 := ws_add_le b (fun i => w*sp i) (fun i => -cmv U sm i)
    have h2 : ws b (fun i => w*sp i) ≤ W^2*ws b sp :=
      ws_le_of_pt hW fun i => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    have h3 : ws b (fun i => -cmv U sm i)=ws b (cmv U sm) := by simp [ws]
    have h4 : ws b (cmv U sm) ≤ S^2*ws b sm := ws_local ht hL.le hU hb.le le_rfl hbt sm
    linarith
  set X := lsq (P 0)+lsq (P n)+ws b sm+ws b sp
  have hP0 := lsq_nonneg (P 0); have hPn := lsq_nonneg (P n)
  have hsm := ws_nonneg b sm; have hsp := ws_nonneg b sp
  have hyp : ws κ1 yp ≤ C1*X := by
    refine hlegp.trans ?_
    have hCA : 0 ≤ C0*(1+A^2) := by positivity
    have : lsq (P 0)+lsq (P n)+ws b T ≤ (1+2*W^2+2*S^2)*X := by
      simp only [X]; nlinarith [sq_nonneg W,sq_nonneg S]
    calc _ ≤ C0*(1+A^2)*((1+2*W^2+2*S^2)*X) := mul_le_mul_of_nonneg_left this hCA
      _ = C1*X := by simp only [C1]; ring
  -- the position, through `U⁻¹`
  have hym : ym=cmv U⁻¹ m1 := by
    rw [← hm1,← cmv_mul,(physical_energy_root_inverse hν zero_le_one hε hs).1,cmv_one]
  have hm1b : ws κ1 m1 ≤ 2*ws b sp+2*(W+2)^2*ws κ1 yp := by
    have e : m1=fun i => sp i+(-(w-friction i)*yp i) := by funext i; simp only [m1]; ring
    rw [e]
    refine (ws_add_le κ1 _ _).trans (add_le_add (by
      have := ws_mono hbk sp; linarith) ?_)
    have : ws κ1 (fun i => -(w-friction i)*yp i) ≤ (W+2)^2*ws κ1 yp := by
      refine ws_le_of_pt (by linarith) fun i => ?_
      rw [norm_mul,norm_neg]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hw ?_)) (norm_nonneg _)
      rw [Complex.norm_real,Real.norm_eq_abs]; exact friction_abs_le i
    linarith
  have hymb : ws κ ym ≤ S^2*ws κ1 m1 := by
    rw [hym]; exact ws_local ht hL.le hUi hκ1.le (min_le_left _ _) (min_le_right _ _) m1
  have hypk : ws κ yp ≤ ws κ1 yp := ws_mono (min_le_left _ _) yp
  have hS2 : 0 ≤ S^2 := sq_nonneg S
  have hyp0 := ws_nonneg κ1 yp
  calc ws κ ym+ws κ yp ≤ S^2*(2*ws b sp+2*(W+2)^2*ws κ1 yp)+ws κ1 yp :=
        add_le_add (hymb.trans (mul_le_mul_of_nonneg_left hm1b hS2)) hypk
    _ ≤ S^2*(2*X+2*(W+2)^2*(C1*X))+C1*X := by
        have h1 : ws b sp ≤ X := by
          have : ws b sp ≤ lsq (P 0)+lsq (P n)+ws b sm+ws b sp := by linarith
          exact this
        have h2 : 0 ≤ 2*(W+2)^2 := by positivity
        have h3 : 2*ws b sp+2*(W+2)^2*ws κ1 yp ≤ 2*X+2*(W+2)^2*(C1*X) :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_left hyp h2)
        exact add_le_add (mul_le_mul_of_nonneg_left h3 hS2) hyp
    _ = _ := by ring

end
end SlabHeat3D
