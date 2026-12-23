import SlabHeat3D.QuantWeighted
import SlabHeat3D.HartreeImages

/-! # Quantitative image window (time window explicit)

`H=⌈2(WT+1)/r⌉`, `|nearImages H|=2H+3`, and the wave mass of `J` round trips is at most
`8J·c·max(Q,1)^J`. -/

namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

theorem card_nearImages (H : ℕ) : ((nearImages H).card:ℝ)=2*H+3 := by
  unfold nearImages
  rw [Int.card_Icc]
  have : ((H:ℤ)+1+1-(-((H:ℤ)+1))).toNat=2*H+3 := by omega
  rw [this]; push_cast; ring

theorem waveMass_le (J : ℕ) {L r : ℝ} (lp : 0<L) (rp : 0<r) :
    waveMass J L r ≤ 8*J*(((L*2)^2/(r/2)^2)/(2*r))*(max ((L/(r/2))^2) 1)^J := by
  unfold waveMass
  have hb : ∀ b : WaveIndex J,pathBound L r b.2.1.val ≤ (((L*2)^2/(r/2)^2)/(2*r))*(max ((L/(r/2))^2) 1)^J := by
    intro b
    unfold pathBound
    have h1 : ((L/(r/2))^2)^b.2.1.val ≤ (max ((L/(r/2))^2) 1)^J :=
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) b.2.1.isLt.le)
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (sum_le_sum fun b _ => hb b).trans (le_of_eq ?_)
  rw [sum_const,card_univ]
  simp only [WaveIndex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

theorem ballistic_image_window_q {r K T : ℝ} (rp : 0<r) (kp : 0≤K) (tp : 0≤T) :
    ∃ (H : ℕ) (D C : ℝ),0<D ∧ 0<C ∧ (H:ℝ) ≤ 2*((1+1/r)*T+1)/r+1 ∧
      D ≤ 1+(2*H+4)*K*imageMass r ∧ C ≤ (1+2/1+2/1)^2*(1+T)^2*(D+1) ∧
    ∀ (M : ℕ) (t : ℝ),0≤t → t≤T*M → ∀ z : ℂ,
      ‖z‖≤boxTail r (K*Real.exp ((1+1/r)*t)) H M →
      ‖z‖≤D*Real.exp (-(M:ℝ)) ∧ (1+t)^((7:ℝ)/6)*‖z‖≤C := by
  let W := 1+1/r
  have wp : 0<W := by unfold W; positivity
  set H := ⌈2*(W*T+1)/r⌉₊
  have hh : 2*(W*T+1)/r ≤ H := Nat.le_ceil _
  have hH : (H:ℝ) ≤ 2*(W*T+1)/r+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have cut := (div_le_iff₀ rp).mp hh
  let U := 1+((nearImages H).card:ℝ)
  have up : 0<U := by unfold U; positivity
  have mp : 0≤ imageMass r := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  let D := 1+U*K*imageMass r
  have dp : 0<D := by unfold D; positivity
  obtain ⟨C,cp,hC,weighted⟩ := ballistic_weighted_error_q tp zero_lt_one zero_lt_one dp zero_lt_one
  have hU : U=2*H+4 := by
    unfold U; rw [card_nearImages]; push_cast; ring
  refine ⟨H,D,C,dp,cp,hH,by unfold D; rw [hU],by simpa using hC,?_⟩
  intro M t ht hw z hz
  have exp : W*t+ -r*H*M/2≤ -(M:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hw wp.le,
      mul_le_mul_of_nonneg_right cut (by positivity : (0:ℝ)≤M)]
  have e : ‖z‖≤D*Real.exp (-(M:ℝ)) := calc
    _ ≤ U*(K*Real.exp (W*t)*Real.exp (-r*H*M/2)*imageMass r) := hz
    _ = U*K*imageMass r*Real.exp (W*t+ -r*H*M/2) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) (Real.exp_le_exp.mpr exp)
      (Real.exp_pos _).le dp.le
  refine ⟨e,weighted M t z ht hw ?_⟩
  simpa only [neg_mul,one_mul] using e.trans (le_add_of_nonneg_right (Real.exp_pos (-t)).le)

theorem physical_image_error_q {ν : ℝ} (hν : 0<ν) :
    ∃ (E r L : ℝ),0<E ∧ 3*E<ν^4 ∧ 0<r ∧ 0<L ∧ ∀ (T : ℝ),0≤T → ∀ (J : ℕ),
    ∃ (D C : ℝ) (H : ℕ),0<D ∧ 0<C ∧ (H:ℝ) ≤ 2*((1+1/r)*T+1)/r+1 ∧
      D ≤ 1+(2*H+4)*waveMass J L r*imageMass r ∧ C ≤ (1+2/1+2/1)^2*(1+T)^2*(D+1) ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤T*M →
      let z := angularSiteMain hν hε hs i j J t-siteImages hν hε hs i j J H t
      ‖z‖≤D*Real.exp (-(M:ℝ)) ∧ (1+t)^((7:ℝ)/6)*‖z‖≤C := by
  obtain ⟨E,r,L,ep,sm,rp,lp,fields⟩ := physical_box_fields hν
  refine ⟨E,r,L,ep,sm,rp,lp,fun T tp J => ?_⟩
  have kp := wave_mass_nonneg J lp rp
  obtain ⟨H,D,C,dp,cp,hH,hD,hC,win⟩ := ballistic_image_window_q rp kp tp
  refine ⟨D,C,H,dp,cp,hH,hD,hC,?_⟩
  intro n M inst ε hε he hs i j t ht hw
  have f := fields n M ε hε he hs i j J t ht
  have data : BoxData r (waveMass J L r*Real.exp ((1+1/r)*t)) (physicalField hν hε hs i j J t) := by
    rw [waveMass,sum_mul]
    exact box_data_sum univ _ f
  have e := integrated_image_error rp (mul_nonneg kp (Real.exp_pos _).le) (i.2-j.2) H data
  have eq : imageReading (i.2-j.2) H (physicalField hν hε hs i j J t)=siteImages hν hε hs i j J H t :=
    finite_continuous_images _ _ univ _ (fun b => (f b).cont)
  rw [eq,←physical_grid_reading] at e
  exact win M t ht hw _ e

/-- `x·t^k·Q^J≤e^{(log(x+1)+k+a log Q)t}` for `t≥1`, `Q≥1`, `J≤at`. -/
theorem polyexp_bound {x t Q a : ℝ} (k J : ℕ) (hx : 0 ≤ x) (ht : 1 ≤ t) (hQ : 1 ≤ Q) (ha : 0 ≤ a)
    (hJ : (J:ℝ) ≤ a*t) :
    x*t^k*Q^J ≤ Real.exp ((Real.log (x+1)+k+a*Real.log Q)*t) := by
  have hl : 0 ≤ Real.log (x+1) := Real.log_nonneg (by linarith)
  have hq : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h1 : x ≤ Real.exp (Real.log (x+1)*t) := by
    calc x ≤ x+1 := by linarith
      _ = Real.exp (Real.log (x+1)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : t^k ≤ Real.exp (k*t) := by
    have : t ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
    calc t^k ≤ Real.exp t^k := pow_le_pow_left₀ (by linarith) this k
      _ = _ := by rw [← Real.exp_nat_mul]
  have h3 : Q^J ≤ Real.exp (a*Real.log Q*t) := by
    rw [← Real.exp_log (by linarith : (0:ℝ)<Q),← Real.exp_nat_mul,Real.exp_log (by linarith : (0:ℝ)<Q)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc x*t^k*Q^J ≤ Real.exp (Real.log (x+1)*t)*Real.exp (k*t)*Real.exp (a*Real.log Q*t) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le) h3 (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; ring_nf

/-- The image-cost exponent. -/
def imgH0 (A r : ℝ) : ℝ := 2*((1+1/r)*A+1)/r+1
def imgExp (A r L c1 : ℝ) : ℝ :=
  max (Real.log (50*(1+A)^2+1)+2+0*Real.log (max ((L/(r/2))^2) 1))
    (Real.log (25*(1+A)^2*((2*imgH0 A r+4)*(8*c1)*(((L*2)^2/(r/2)^2)/(2*r))*imageMass r)+1)+4+
      c1*Real.log (max ((L/(r/2))^2) 1))+1

/-- **The image constant is `e^{O(1+B)}`.** -/
theorem img_const_bound {A r L c1 B D K : ℝ} {J H : ℕ} (ha : 0 ≤ A) (rp : 0<r) (lp : 0<L) (hc1 : 0 ≤ c1)
    (hb : 0 ≤ B) (dp : 0<D) (hJ : (J:ℝ) ≤ c1*(1+B)) (hH : (H:ℝ) ≤ 2*((1+1/r)*(B*A)+1)/r+1)
    (hD : D ≤ 1+(2*H+4)*waveMass J L r*imageMass r) (hK : K ≤ (1+2/1+2/1)^2*(1+B*A)^2*(D+1)) :
    K ≤ Real.exp (imgExp A r L c1*(1+B)) ∧ (H:ℝ) ≤ imgH0 A r*(1+B) := by
  set t := 1+B with htdef
  have ht : 1 ≤ t := by linarith
  set h0 := imgH0 A r
  set cw := ((L*2)^2/(r/2)^2)/(2*r)
  set Q := max ((L/(r/2))^2) 1
  have hQ : 1 ≤ Q := le_max_right _ _
  have im0 : 0 ≤ imageMass r := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have cw0 : 0 ≤ cw := by positivity
  have h00 : 0 ≤ h0 := by simp only [h0,imgH0]; positivity
  have hBA : 1+B*A ≤ (1+A)*t := by rw [htdef]; nlinarith
  have hHt : (H:ℝ) ≤ h0*t := by
    refine hH.trans ?_
    have : 2*((1+1/r)*(B*A)+1)/r ≤ 2*((1+1/r)*A+1)/r*(1+B) := by
      rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ rp.le
      have : 0 ≤ (1+1/r)*A := by positivity
      nlinarith
    simp only [h0,imgH0]; rw [htdef]; nlinarith
  refine ⟨?_,hHt⟩
  have hw0 : 0 ≤ waveMass J L r := wave_mass_nonneg J lp rp
  have hwm : waveMass J L r ≤ 8*c1*t*cw*Q^J := by
    refine (waveMass_le J lp rp).trans ?_
    have h8 : 8*(J:ℝ) ≤ 8*c1*t := by linarith
    have hq : 0 ≤ cw*Q^J := by positivity
    calc 8*(J:ℝ)*cw*Q^J = 8*(J:ℝ)*(cw*Q^J) := by ring
      _ ≤ 8*c1*t*(cw*Q^J) := mul_le_mul_of_nonneg_right h8 hq
      _ = _ := by ring
  have hHt' : 2*(H:ℝ)+4 ≤ (2*h0+4)*t := by nlinarith
  have e1 : D+1 ≤ 2+((2*h0+4)*t)*(8*c1*t*cw*Q^J)*imageMass r := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul hHt' hwm hw0 (by positivity)) im0
    linarith
  have e2 : (1+2/1+2/1:ℝ)^2*(1+B*A)^2 ≤ 25*(1+A)^2*t^2 := by
    have h := pow_le_pow_left₀ (by positivity) hBA 2
    rw [mul_pow] at h
    norm_num; linarith
  have hKX : K ≤ (50*(1+A)^2)*t^2*Q^0+(25*(1+A)^2*((2*h0+4)*(8*c1)*cw*imageMass r))*t^4*Q^J := by
    have hD1 : 0 ≤ D+1 := by linarith
    calc K ≤ _ := hK
      _ ≤ 25*(1+A)^2*t^2*(2+((2*h0+4)*t)*(8*c1*t*cw*Q^J)*imageMass r) :=
          mul_le_mul e2 e1 hD1 (by positivity)
      _ = _ := by ring
  have p1 := polyexp_bound (x:=50*(1+A)^2) (Q:=Q) (a:=0) 2 0 (by positivity) ht hQ le_rfl (by simp)
  have p2 := polyexp_bound (x:=25*(1+A)^2*((2*h0+4)*(8*c1)*cw*imageMass r)) (Q:=Q) (a:=c1) 4 J
    (by positivity) ht hQ hc1 hJ
  refine hKX.trans ((add_le_add p1 p2).trans ((exp_sum_bound ht).trans (le_of_eq ?_)))
  simp only [imgExp,h0,cw,Q]; push_cast
  congr 1

theorem weighted_hartree_images_q {ν A : ℝ} (hν : 0<ν) (ha : 0≤A) :
    ∃ E c2 : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c2 ∧ ∃ N : ℕ,∀ B : ℝ,0 ≤ B →
    ∃ C : ℝ,0<C ∧ C ≤ Real.exp (c2*(1+B)) ∧ ∃ J H : ℕ,0<J ∧ (J:ℝ) ≤ c2*(1+B) ∧ (H:ℝ) ≤ c2*(1+B) ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
      let hg : (0:ℝ)≤1 := by norm_num
      let U := hartreeEnergyRoot n M hν hg hε hs
      (1+t)^((7:ℝ)/6)*‖(positionReading U U⁻¹ t i j:ℂ)-siteImages hν hε hs i j J H t‖≤C := by
  obtain ⟨E,c1,ep,sm,hc1,N,chooseB⟩ := weighted_hartree_path_error_q hν
  obtain ⟨F,r,L,fp,_,rp,lp,img⟩ := physical_image_error_q hν
  set ce := imgExp A r L c1
  set c2 := max c1 (max (ce) (imgH0 A r))+1+1
  have hm : c1 ≤ max c1 (max ce (imgH0 A r)) ∧ ce ≤ max c1 (max ce (imgH0 A r)) ∧
      imgH0 A r ≤ max c1 (max ce (imgH0 A r)) :=
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  have hc2 : 0 ≤ c2 := by simp only [c2]; linarith [hm.1]
  refine ⟨min E F,c2,lt_min ep fp,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)) sm,hc2,N,fun B hb => ?_⟩
  obtain ⟨C,cp,hC,J,jp,hJ,old⟩ := chooseB B hb
  obtain ⟨D,K,H,dp,kp,hH,hD,hK,images⟩ := img (B*A) (mul_nonneg hb ha) J
  obtain ⟨hK2,hHt⟩ := img_const_bound ha rp lp hc1 hb dp hJ hH hD hK
  have ht : (1:ℝ) ≤ 1+B := by linarith
  have hC2 : C+K ≤ Real.exp (c2*(1+B)) := by
    refine ((add_le_add hC hK2).trans (exp_sum_bound ht)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    have := max_le_max hm.1 hm.2.1
    simp only [c2]; linarith [max_le hm.1 hm.2.1]
  refine ⟨C+K,add_pos cp kp,hC2,J,H,jp,hJ.trans (mul_le_mul_of_nonneg_right (by simp only [c2]; linarith [hm.1]) (by linarith)),
    hHt.trans (mul_le_mul_of_nonneg_right (by simp only [c2]; linarith [hm.2.2]) (by linarith)),?_⟩
  intro n M inst hn aspect ε hε he hs i j t ht hw hg U
  have tm : t≤B*A*M := by rw [mul_assoc]; exact hw.trans (mul_le_mul_of_nonneg_left aspect hb)
  have e := old n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw
  have g := (images n M ε hε (he.trans (min_le_right ..)) hs i j t ht tm).2
  rw [←angular_site_main_eq] at e
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (angularSiteMain hν hε hs i j J t) _) (by positivity : 0≤(1+t)^((7:ℝ)/6))).trans
  rw [mul_add]
  exact add_le_add e g

end
end SlabHeat3D
