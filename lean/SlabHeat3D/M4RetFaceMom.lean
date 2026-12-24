import SlabHeat3D.M4RetSplit

/-!
# M4: face moments are local

directional.tex, le:dir-boundary: "All face forms use fixed distances and are exponentially local in
energy coordinates", and pr:dir-energy: "the boundary correction `H_b` costs only additive face terms".
For the slab generator `B=B_1`, `‖ΓB^ly‖^2≤2K^l(‖y‖^2_{w}+l\,e^2γ^{2l}‖y‖^2)` with `w` an exponential
face weight, `e=‖U-U_{free}‖=O(ε)` and `γ` a bound of `‖B‖` (`faceMom_local`). The free root decays in
the torus metric (`free_root_torus`), since `torusSteps≤faceDist+1` (`torus_le_face`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem vm_le_int {m : ℕ} [NeZero m] (z : ZMod m) (k : ℤ) (hk : (k : ZMod m)=z) : z.valMinAbs.natAbs ≤ k.natAbs := by
  refine ZMod.natAbs_min_of_le_div_two m z.valMinAbs k ?_ (ZMod.natAbs_valMinAbs_le z)
  rw [ZMod.coe_valMinAbs,hk]

theorem normal_le_depth (a b : Fin (n+1)) :
    (zN (b-a)).valMinAbs.natAbs ≤ min a.val (n-a.val)+min b.val (n-b.val)+1 := by
  have ha := a.isLt; have hb := b.isLt
  have key : ∀ k : ℤ,((k : ZMod (n+1)))=zN (b-a) → (zN (b-a)).valMinAbs.natAbs ≤ k.natAbs :=
    fun k hk => vm_le_int _ k hk
  have cast : ∀ c : ℤ,(((b.val:ℤ)-a.val+c*(n+1) : ℤ) : ZMod (n+1))=zN (b-a) := by
    intro c
    push_cast
    have e1 : ((b.val : ℕ) : ZMod (n+1))=zN b := Fin.cast_val_eq_self b
    have e2 : ((a.val : ℕ) : ZMod (n+1))=zN a := Fin.cast_val_eq_self a
    have e3 : ((n:ZMod (n+1))+1)=0 := by exact_mod_cast ZMod.natCast_self (n+1)
    rw [e1,e2,e3,mul_zero,add_zero,sub_eq_add_neg,sub_eq_add_neg,zN_add,zN_neg]
  have k0 := key _ (cast 0)
  have k1 := key _ (cast 1)
  have k2 := key _ (cast (-1))
  simp only [zero_mul,add_zero,one_mul,neg_mul] at k0 k1 k2
  omega

omit [NeZero M] in
theorem torus_le_face (x y : Site n M) : torusSteps x y ≤ faceDist x y+1 := by
  have h := normal_le_depth x.1 y.1
  simp only [torusSteps,tnorm,faceDist,trd,faceDepth,Prod.fst_sub,Prod.snd_sub]
  omega

/-- **The free root decays in the torus metric.** -/
theorem free_root_torus {ν : ℝ} (hν : 0<ν) : ∃ s Q : ℝ,0<s ∧ 0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M] (x y : Site n M),
    |freeRoot n M hν x y| ≤ Q*Real.exp (-s*torusSteps x y) := by
  obtain ⟨t,s0,Q0,Qi,AU,K1,KF,ht,hts,hQ0,-,-,-,hb⟩ := bare_consts hν
  obtain ⟨sf,hsf,L,hL,hX⟩ := face_root_exp hν
  refine ⟨min t sf,Q0+L*Real.exp sf,lt_min ht hsf,by positivity,fun n M _ x y => ?_⟩
  have b1 := ((hb n M 0).1 x y)
  have b2 := hX n M x y
  have hm1 : min t sf ≤ t := min_le_left _ _
  have hm2 : min t sf ≤ sf := min_le_right _ _
  have T0 : (0:ℝ) ≤ torusSteps x y := Nat.cast_nonneg _
  have tf : (torusSteps x y:ℝ) ≤ faceDist x y+1 := by exact_mod_cast torus_le_face x y
  have e1 : Real.exp (-t*torusSteps x y) ≤ Real.exp (-(min t sf)*torusSteps x y) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (-sf*faceDist x y) ≤ Real.exp sf*Real.exp (-(min t sf)*torusSteps x y) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : (min t sf)*torusSteps x y ≤ sf*(faceDist x y+1) :=
      mul_le_mul hm2 tf T0 hsf.le
    nlinarith
  have tri : |freeRoot n M hν x y| ≤ |bareRoot ν n M x y|+|(freeRoot n M hν-bareRoot ν n M) x y| := by
    rw [Matrix.sub_apply]
    calc _=|bareRoot ν n M x y+(freeRoot n M hν x y-bareRoot ν n M x y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have := mul_le_mul_of_nonneg_left e1 hQ0
  have := mul_le_mul_of_nonneg_left e2 hL.le
  nlinarith

theorem sq_mulVec_opn {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℝ) (v : X → ℝ) :
    ∑ x,(A *ᵥ v) x^2 ≤ ‖A‖^2*∑ x,v x^2 := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ X)‖^2 ≤ (‖A‖*‖(WithLp.toLp 2 v : EuclideanSpace ℝ X)‖)^2 := by
    have : (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ X)=(WithLp.toLp 2 (A *ᵥ (WithLp.ofLp (WithLp.toLp 2 v)))) := rfl
    rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h2
  simpa [Real.norm_eq_abs,sq_abs] using h2

/-- The face weight `e^{-(t/2)d}` moved through a root close to the free root. -/
theorem root_move {U W : Matrix I I ℝ} {e Q s t : ℝ} (he : ‖U-W‖ ≤ e) (hQ : 0 ≤ Q) (ht : 0<t) (hts : t ≤ s)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-s*torusSteps i j)) (x : I → ℝ) :
    ∑ l,eW t 0 1 l*(U *ᵥ x) l^2 ≤ 2*mvC Q s t*∑ l,eW t 0 1 l*x l^2+2*e^2*∑ l,x l^2 := by
  have mv := move_vec W hQ ht hts hW le_rfl zero_le_one x
  have dn := sq_mulVec_opn (U-W) x
  have e2 : ‖U-W‖^2 ≤ e^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hw1 : ∀ l,eW (n:=n) (M:=M) t 0 1 l ≤ 1 := fun l => by
    unfold eW; rw [zero_add,one_mul]; apply Real.exp_le_one_iff.mpr
    have : (0:ℝ) ≤ depthR l := Nat.cast_nonneg _
    nlinarith
  have hw0 : ∀ l,0 ≤ eW (n:=n) (M:=M) t 0 1 l := fun l => eW_nonneg le_rfl zero_le_one l
  have split : ∀ l,eW t 0 1 l*(U *ᵥ x) l^2 ≤ 2*(eW t 0 1 l*(∑ u,W l u*x u)^2)+2*((U-W) *ᵥ x) l^2 := by
    intro l
    have e : (U *ᵥ x) l=(∑ u,W l u*x u)+((U-W) *ᵥ x) l := by
      simp only [mulVec,dotProduct,Matrix.sub_apply,sub_mul,sum_sub_distrib]; ring
    rw [e]
    have := hw1 l; have := hw0 l
    have := sq_nonneg (((U-W) *ᵥ x) l)
    nlinarith [sq_nonneg ((∑ u,W l u*x u)-((U-W) *ᵥ x) l)]
  calc ∑ l,eW t 0 1 l*(U *ᵥ x) l^2 ≤ ∑ l,(2*(eW t 0 1 l*(∑ u,W l u*x u)^2)+2*((U-W) *ᵥ x) l^2) :=
        sum_le_sum fun l _ => split l
    _=2*∑ l,eW t 0 1 l*(∑ u,W l u*x u)^2+2*∑ l,((U-W) *ᵥ x) l^2 := by rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ _ := by
      have : ∑ l,((U-W) *ᵥ x) l^2 ≤ e^2*∑ l,x l^2 :=
        dn.trans (mul_le_mul_of_nonneg_right e2 (sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith

theorem wsum_one_eq (y : J → ℝ) : wsum (fun _ => 1) y=∑ x,y x^2 := by
  simp only [wsum,one_mul,Fintype.sum_sum_type]

/-- **One step of the slab generator** in the face weight. -/
theorem drift_step {U W : Matrix I I ℝ} (hU : Uᵀ=U) {e Q s t : ℝ} (he : ‖U-W‖ ≤ e) (hQ : 0 ≤ Q) (ht : 0<t)
    (hts : t ≤ s) (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-s*torusSteps i j)) (y : J → ℝ) :
    wsum (eW t 0 1) ((energyDriftMatrix U)ᵀ *ᵥ y) ≤
      (4*mvC Q s t+8)*wsum (eW t 0 1) y+4*e^2*wsum (fun _ => 1) y := by
  obtain ⟨h1,h2⟩ := driftTU_apply U hU y
  set yl : I → ℝ := fun i => y (Sum.inl i)
  set yr : I → ℝ := fun i => y (Sum.inr i)
  set m := mvC Q s t
  have r1 := root_move he hQ ht hts hW yr
  have r2 := root_move he hQ ht hts hW yl
  have hw0 : ∀ l,0 ≤ eW (n:=n) (M:=M) t 0 1 l := fun l => eW_nonneg le_rfl zero_le_one l
  have c1 : ∀ l,((energyDriftMatrix U)ᵀ *ᵥ y) (Sum.inl l)=-(U *ᵥ yr) l := fun l => congrFun h1 l
  have c2 : ∀ l,((energyDriftMatrix U)ᵀ *ᵥ y) (Sum.inr l)=(U *ᵥ yl) l-friction l*yr l := fun l => congrFun h2 l
  have fr : ∀ l : I,(friction l)^2 ≤ 4 := fun l => by
    have := friction_abs_le (n:=n) (M:=M) l; nlinarith [abs_nonneg (friction l),sq_abs (friction l)]
  have p2 : ∀ l,eW t 0 1 l*((U *ᵥ yl) l-friction l*yr l)^2 ≤ 2*(eW t 0 1 l*(U *ᵥ yl) l^2)+8*(eW t 0 1 l*yr l^2) := by
    intro l
    have := hw0 l; have := fr l
    have q : ((U *ᵥ yl) l-friction l*yr l)^2 ≤ 2*(U *ᵥ yl) l^2+2*(friction l^2*yr l^2) := by
      nlinarith [sq_nonneg ((U *ᵥ yl) l+friction l*yr l)]
    have q2 : friction l^2*yr l^2 ≤ 4*yr l^2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left q (hw0 l),mul_le_mul_of_nonneg_left q2 (hw0 l)]
  have m1 : 1 ≤ m := one_le_mvC _ _ _
  unfold wsum
  simp only [c1,c2,neg_sq]
  have s2 := sum_le_sum fun l (_ : l ∈ univ) => p2 l
  rw [sum_add_distrib,← mul_sum,← mul_sum] at s2
  have L0 : 0 ≤ ∑ l,eW t 0 1 l*yl l^2 := sum_nonneg fun l _ => mul_nonneg (hw0 l) (sq_nonneg _)
  have R0 : 0 ≤ ∑ l,eW t 0 1 l*yr l^2 := sum_nonneg fun l _ => mul_nonneg (hw0 l) (sq_nonneg _)
  have e0 : 0 ≤ e^2 := sq_nonneg _
  have Sl : 0 ≤ ∑ l,yl l^2 := sum_nonneg fun l _ => sq_nonneg _
  have Sr : 0 ≤ ∑ l,yr l^2 := sum_nonneg fun l _ => sq_nonneg _
  change _ ≤ (4*m+8)*(∑ l,eW t 0 1 l*yl l^2+∑ l,eW t 0 1 l*yr l^2)+4*e^2*(∑ l,1*yl l^2+∑ l,1*yr l^2)
  simp only [one_mul]
  nlinarith

/-- **The face weight through powers of the generator.** -/
theorem drift_pow {B : Matrix J J ℝ} {K e γ : ℝ} {ρ : I → ℝ} (hK : 1 ≤ K) (hγ : 1 ≤ γ)
    (hstep : ∀ y,wsum ρ (B *ᵥ y) ≤ K*wsum ρ y+K*e^2*wsum (fun _ => 1) y)
    (hnorm : ∀ y,wsum (fun _ => 1) (B *ᵥ y) ≤ γ^2*wsum (fun _ => 1) y) (hρ : ∀ l,0 ≤ ρ l) :
    ∀ (l : ℕ) (y : J → ℝ),wsum ρ ((B^l) *ᵥ y) ≤ K^l*(wsum ρ y+l*e^2*γ^(2*l)*wsum (fun _ => 1) y) := by
  have pos1 : ∀ y : J → ℝ,0 ≤ wsum (fun _ : I => (1:ℝ)) y := fun y => by
    unfold wsum; positivity
  have nl : ∀ (l : ℕ) y,wsum (fun _ => 1) ((B^l) *ᵥ y) ≤ γ^(2*l)*wsum (fun _ => 1) y := by
    intro l; induction l with
    | zero => intro y; simp
    | succ l ih =>
      intro y
      rw [pow_succ',← mulVec_mulVec]
      refine (hnorm _).trans ?_
      have := mul_le_mul_of_nonneg_left (ih y) (sq_nonneg γ)
      rw [show 2*(l+1)=2+2*l by ring,pow_add,mul_assoc]; nlinarith
  intro l; induction l with
  | zero => intro y; simp
  | succ l ih =>
    intro y
    rw [pow_succ',← mulVec_mulVec]
    refine (hstep _).trans ?_
    have a := ih y
    have b := nl l y
    have K0 : 0 ≤ K := by linarith
    have Kl : 0 ≤ K^l := pow_nonneg K0 l
    have g1 : γ^(2*l) ≤ γ^(2*(l+1)) := pow_le_pow_right₀ hγ (by omega)
    have W0 := pos1 y
    have e0 : 0 ≤ e^2 := sq_nonneg _
    have hKK : K ≤ K^(l+1) := by
      calc K=K*1 := by ring
        _ ≤ K*K^l := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) K0
        _=K^(l+1) := by rw [pow_succ']
    set A := wsum ρ y
    set Wy := wsum (fun _ : I => (1:ℝ)) y
    set g := γ^(2*l)
    set G' := γ^(2*(l+1))
    set k := K^(l+1)
    have ek : K*K^l=k := by simp only [k]; rw [pow_succ']
    have P0 : 0 ≤ e^2*Wy := mul_nonneg e0 W0
    have g0 : 0 ≤ g := by positivity
    have u1 : K*wsum ρ (B^l *ᵥ y) ≤ k*(A+l*e^2*g*Wy) := by
      have := mul_le_mul_of_nonneg_left a K0; rw [← mul_assoc,ek] at this; exact this
    have u2 : K*e^2*wsum (fun _ => 1) (B^l *ᵥ y) ≤ K*(e^2*Wy)*g := by
      have := mul_le_mul_of_nonneg_left b (mul_nonneg K0 e0); nlinarith
    have u3 : K*(e^2*Wy)*g ≤ k*(e^2*Wy)*G' :=
      mul_le_mul (mul_le_mul_of_nonneg_right hKK P0) g1 g0 (by positivity)
    have u4 : k*((l:ℝ)*e^2*g*Wy) ≤ k*((l:ℝ)*e^2*G'*Wy) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (l:ℝ)*e^2*g*Wy=((l:ℝ)*(e^2*Wy))*g := by ring
      have h2 : (l:ℝ)*e^2*G'*Wy=((l:ℝ)*(e^2*Wy))*G' := by ring
      rw [this,h2]; exact mul_le_mul_of_nonneg_left g1 (by positivity)
    push_cast
    have : k*(A+((l:ℝ)+1)*e^2*G'*Wy)=k*A+k*((l:ℝ)*e^2*G'*Wy)+k*(e^2*Wy)*G' := by ring
    rw [this]
    have : k*(A+l*e^2*g*Wy)=k*A+k*((l:ℝ)*e^2*g*Wy) := by ring
    linarith

theorem faceMom_wsum (hn : 0<n) {t : ℝ} (U : Matrix I I ℝ) (y : J → ℝ) (l : ℕ) :
    faceMom U y l^2 ≤ 2*wsum (eW t 0 1) ((((energyDriftMatrix U)ᵀ)^l) *ᵥ y) := by
  rw [faceMom_sq hn,faceGamma_diag]
  set v := (((energyDriftMatrix U)ᵀ)^l) *ᵥ y
  have e : bil (diagonal (Sum.elim 0 (friction (n:=n) (M:=M)))) v v=∑ i,friction i*v (Sum.inr i)^2 := by
    simp only [bil,diagonal_apply,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,sum_const_zero,zero_add]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  have pt : ∀ i : I,friction i*v (Sum.inr i)^2 ≤ 2*(eW t 0 1 i*v (Sum.inr i)^2) := by
    intro i
    by_cases h : friction i=0
    · rw [h,zero_mul]; exact mul_nonneg zero_le_two (mul_nonneg (eW_nonneg le_rfl zero_le_one i) (sq_nonneg _))
    · have hd : depthR i=0 := by
        unfold friction at h
        unfold depthR
        have hi := i.1.isLt
        split_ifs at h with h1 h2 h2
        · rw [h1]; simp
        · rw [h1]; simp
        · have : i.1.val=n := by rw [h2]; simp
          rw [this]; simp
        · simp at h
      have ew : eW (n:=n) (M:=M) t 0 1 i=1 := by unfold eW; rw [hd]; simp
      rw [ew]
      have := friction_abs_le (n:=n) (M:=M) i
      have := sq_nonneg (v (Sum.inr i))
      nlinarith [le_abs_self (friction i)]
  calc ∑ i,friction i*v (Sum.inr i)^2 ≤ ∑ i,2*(eW t 0 1 i*v (Sum.inr i)^2) := sum_le_sum fun i _ => pt i
    _ ≤ 2*wsum (eW t 0 1) v := by
      rw [← mul_sum]; unfold wsum
      have : 0 ≤ ∑ l,eW (n:=n) (M:=M) t 0 1 l*v (Sum.inl l)^2 :=
        sum_nonneg fun l _ => mul_nonneg (eW_nonneg le_rfl zero_le_one l) (sq_nonneg _)
      linarith

theorem wsum_eW_faceWt (t : ℝ) (y : J → ℝ) :
    wsum (eW t 0 1) y=∑ x,faceWt (t/2) (jSite x)*y x^2 := by
  simp only [wsum,Fintype.sum_sum_type,jSite,Sum.elim_inl,Sum.elim_inr,id]
  congr 1 <;> refine sum_congr rfl fun l _ => ?_ <;> simp [eW,faceWt,depthR,faceDepth,neg_mul]

/-- **Face moments are local**: `‖ΓB^ly‖^2≤2K^l(‖y‖^2_{w}+l\,e^2γ^{2l}‖y‖^2)` with the face weight
`w=e^{-(t/2)d}` and `e` the root shift. -/
theorem faceMom_local {ν : ℝ} (hν : 0<ν) : ∃ t K γ : ℝ,0<t ∧ 1 ≤ K ∧ 1 ≤ γ ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),0<n → ∀ (l : ℕ) (y : SlabCoord (Site n M) → ℝ),
      faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2 ≤
        2*K^l*(∑ x,faceWt (t/2) (jSite x)*y x^2+l*(rootShiftC ν ε)^2*γ^(2*l)*∑ x,y x^2) := by
  obtain ⟨s,Q,hs0,hQ,hW⟩ := free_root_torus hν
  refine ⟨s,4*mvC Q s s+8,max (driftCost ν 1) 1,hs0,by have := one_le_mvC Q s s; linarith,le_max_right _ _,?_⟩
  intro n M _ ε hε hs hn l y
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  have hU : Uᵀ=U := root_symm hν zero_le_one hε hs
  set K := 4*mvC Q s s+8
  have hK : 1 ≤ K := by have := one_le_mvC Q s s; simp only [K]; linarith
  set γ := max (driftCost ν 1) 1
  have hγ : 1 ≤ γ := le_max_right _ _
  have hB : ‖(energyDriftMatrix U)ᵀ‖ ≤ γ := by
    rw [transpose_norm192]
    exact (op192 (zero_le_one.trans (drift_cost_one zero_le_one)) (energy_drift_bound hν zero_le_one hε hs)).trans
      (le_max_left _ _)
  have hstep : ∀ y,wsum (eW s 0 1) ((energyDriftMatrix U)ᵀ *ᵥ y) ≤
      K*wsum (eW s 0 1) y+K*(rootShiftC ν ε)^2*wsum (fun _ => 1) y := by
    intro y
    have := drift_step hU (hroot_diff_norm hν hε hs) hQ hs0 le_rfl (hW n M) y
    have : 4*(rootShiftC ν ε)^2*wsum (fun _ => 1) y ≤ K*(rootShiftC ν ε)^2*wsum (fun _ => 1) y := by
      apply mul_le_mul_of_nonneg_right _ (by unfold wsum; positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := one_le_mvC Q s s; simp only [K]; linarith
    linarith
  have hnorm : ∀ y,wsum (fun _ => 1) ((energyDriftMatrix U)ᵀ *ᵥ y) ≤ γ^2*wsum (fun _ => 1) y := by
    intro y
    rw [wsum_one_eq,wsum_one_eq]
    refine (sq_mulVec_opn _ y).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) hB 2
  have it := drift_pow hK hγ hstep hnorm (fun l => eW_nonneg le_rfl zero_le_one l) l y
  have fm := faceMom_wsum (t:=s) hn U y l
  rw [wsum_eW_faceWt (y:=y),wsum_one_eq] at it
  linarith

end
end SlabHeat3D
