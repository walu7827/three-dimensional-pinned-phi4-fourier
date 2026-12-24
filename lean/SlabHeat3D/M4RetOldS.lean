import SlabHeat3D.M4RetOld
import SlabHeat3D.M4RetNewest

/-!
# M4: le:dir-return, second line, the weighted old part

directional.tex, proof of le:dir-return: "Every output leg now carries a factor `S` ... the weights
on read slots are expanded in physical rows and summed with the offsets, and those on unread legs
stay bounded operators at the output." On the three read slots the weight moves onto the reading
columns (`read3_prodOp`); the rows `S^*a_i` are then expanded in physical columns, at the cost of
the trilinear sum of the coefficient bounds (`read3_expand`).
-/

namespace SlabHeat3D
open Finset Function Tensor Matrix
open scoped Matrix.Norms.L2Operator

section gen
variable {J : Type} [Fintype J] [DecidableEq J] {j : ℕ}

/-- The weight off the three marked slots. -/
def offSlots (s : Fin 3 → Fin j) (S : Matrix J J ℝ) : Fin j → Matrix J J ℝ :=
  fun h => if h=s 0 ∨ h=s 1 ∨ h=s 2 then 1 else S

theorem prodOp_split3 (s : Fin 3 → Fin j) (hs : Injective s) (S : Matrix J J ℝ) (W : Ten J j) :
    prodOp (fun _ => S) W=legOp S (s 0) (legOp S (s 1) (legOp S (s 2) (prodOp (offSlots s S) W))) := by
  have n01 : s 0 ≠ s 1 := hs.ne (by decide)
  have n02 : s 0 ≠ s 2 := hs.ne (by decide)
  have n12 : s 1 ≠ s 2 := hs.ne (by decide)
  have e : legOp S (s 0) (legOp S (s 1) (legOp S (s 2) (prodOp (offSlots s S) W)))=
      ((legOp S (s 0)).comp ((legOp S (s 1)).comp ((legOp S (s 2)).comp (prodOp (offSlots s S))))) W := rfl
  rw [e,legOp_eq_prodOp,legOp_eq_prodOp,legOp_eq_prodOp,prodOp_comp,prodOp_comp,prodOp_comp]
  congr 2
  funext h
  by_cases h0 : h=s 0
  · subst h0; simp [offSlots,update_of_ne n01,update_of_ne n02]
  · by_cases h1 : h=s 1
    · subst h1; simp [offSlots,update_of_ne h0,update_of_ne n12]
    · by_cases h2 : h=s 2
      · subst h2; simp [offSlots,update_of_ne h0,update_of_ne h1]
      · simp [offSlots,update_of_ne h0,update_of_ne h1,update_of_ne h2,h0,h1,h2]

theorem offSlots_comm (s : Fin 3 → Fin j) (hs : Injective s) (S M : Matrix J J ℝ) (k : Fin 3) :
    (prodOp (offSlots s S)).comp (legOp M (s k))=(legOp M (s k)).comp (prodOp (offSlots s S)) := by
  have hk : offSlots s S (s k)=1 := by
    unfold offSlots; fin_cases k <;> simp
  rw [prodOp_legOp,legOp_eq_prodOp,prodOp_comp]
  congr 1; funext h
  by_cases e : h=s k
  · subst e; simp [hk]
  · simp [update_of_ne e]

theorem offSlots_norm (s : Fin 3 → Fin j) {S : Matrix J J ℝ} {cS : ℝ} (hS : ‖S‖ ≤ cS) :
    ‖prodOp (offSlots s S)‖ ≤ (max 1 cS)^j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have h := prodOp_norm_le (offSlots s S) (c:=fun _ => max 1 cS) (fun _ => by positivity) (fun h => by
    unfold offSlots; split_ifs
    · exact mat_norm_one_le.trans (le_max_left _ _)
    · exact hS.trans (le_max_right _ _)) W
  simpa [prod_const,card_univ,Fintype.card_fin] using h

/-- **The weight on the read slots moves onto the columns**: reading `S^{⊗j}W` with columns `c`
costs `(max 1 c_S)^j` against reading `W` with the columns `S^Tc`. -/
theorem read3_prodOp {ι : Type*} [Fintype ι] (s : Fin 3 → Fin j) (hs : Injective s) (dd : J)
    (c : Fin 3 → ι → J → ℝ) {S : Matrix J J ℝ} {cS : ℝ} (hS : ‖S‖ ≤ cS) (W : Ten J j) :
    ∑ q,read3 s hs c (prodOp (fun _ => S) W) q^2 ≤
      ((max 1 cS)^j)^2*∑ q,read3 s hs (fun k i => Sᵀ *ᵥ c k i) W q^2 := by
  simp_rw [prodOp_split3 s hs S W,read3_three s hs c (fun _ => S)]
  refine (read3_comm s hs dd _ (prodOp (offSlots s S)) (fun M k => offSlots_comm s hs S M k) W).trans ?_
  gcongr
  exact offSlots_norm s hS

theorem euclid_norm_toLp {X : Type*} [Fintype X] (f : X → ℝ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ X)‖=√(∑ x,f x^2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs,sq_abs]

/-- **Trilinear expansion of the reading rows**: if `c_k(i)=∑_mβ_{k,m}(i)e_{k,m}(i)` with
`|β_{k,m}|≤b_{k,m}`, the reading by `c` is at most `∑_μ∏_kb_{k,μ_k}` times the readings by `e_{·,μ}`. -/
theorem read3_expand {ι Λ : Type*} [Fintype ι] [Fintype Λ] [DecidableEq Λ] (s : Fin 3 → Fin j) (hs : Injective s)
    (c : Fin 3 → ι → J → ℝ) (β : Fin 3 → Λ → ι → ℝ) (e : Fin 3 → Λ → ι → J → ℝ) (b : Fin 3 → Λ → ℝ)
    (hc : ∀ k i,c k i=∑ m,β k m i • e k m i) (hb : ∀ k m,0 ≤ b k m) (hβ : ∀ k m i,|β k m i| ≤ b k m)
    (W : Ten J j) :
    √(∑ q,read3 s hs c W q^2) ≤
      ∑ μ : Fin 3 → Λ,(∏ k,b k (μ k))*√(∑ q,read3 s hs (fun k i => e k (μ k) i) W q^2) := by
  have hpt : ∀ q : ι × (Rest s → J),read3 s hs c W q=
      ∑ μ : Fin 3 → Λ,(∏ k,β k (μ k) q.1)*read3 s hs (fun k i => e k (μ k) i) W q := by
    intro q
    simp only [read3,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have hp : ∏ k,c k q.1 (y k)=∑ μ : Fin 3 → Λ,∏ k,β k (μ k) q.1*e k (μ k) q.1 (y k) := by
      simp_rw [hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
    rw [hp,sum_mul]
    refine sum_congr rfl fun μ _ => ?_
    rw [prod_mul_distrib]; ring
  set V : (Fin 3 → Λ) → EuclideanSpace ℝ (ι × (Rest s → J)) := fun μ =>
    WithLp.toLp 2 fun q => (∏ k,β k (μ k) q.1)*read3 s hs (fun k i => e k (μ k) i) W q
  have hsum : (WithLp.toLp 2 (read3 s hs c W) : EuclideanSpace ℝ (ι × (Rest s → J)))=∑ μ,V μ := by
    ext q
    simp only [V,WithLp.ofLp_sum,Finset.sum_apply]
    exact hpt q
  rw [← euclid_norm_toLp,hsum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ => ?_)
  have hB : 0 ≤ ∏ k,b k (μ k) := prod_nonneg fun k _ => hb k _
  rw [euclid_norm_toLp,← Real.sqrt_sq hB,← Real.sqrt_mul (sq_nonneg _),mul_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun q _ => ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs,abs_prod]
  exact pow_le_pow_left₀ (prod_nonneg fun k _ => abs_nonneg _)
    (prod_le_prod (fun k _ => abs_nonneg _) fun k _ => hβ k _ _) 2

end gen

section Site
open FiniteMin
set_option backward.isDefEq.respectTransparency false
variable {n M : ℕ} [NeZero M]
local notation "IS" => Site n M
local notation "JS" => SlabCoord (Site n M)

/-- **The weighted old part as an average of rise terms** (`old_split` with the weight `S` on every
output leg): `𝖣^↓𝒮e^{τ𝖢}𝖱x+6𝖳(K,SΦ)x=-(c_d/(d+3)!)·Sym Ret 𝒮∑_{σ∉newest}e^{τ𝖢}E_σx`. -/
theorem old_split_S (A : Matrix IS IS ℝ) (Sw Mm : Matrix JS JS ℝ) (τ : ℝ) (d : ℕ) (dd : JS) (x : Ten JS (d+1))
    (hx : SlotSymmetric x.ofLp) :
    descL A d (prodOp (fun _ => Sw) (NormedSpace.exp (τ • cSum (j:=d+3) Mm) (riseL A d x)))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer A (Sw*flowMat Mm τ)) (Sw*flowMat Mm τ) x.ofLp)=
      (-((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2/((d+3).factorial:ℝ))) •
        symL (d+1) (retL A d (prodOp (fun _ => Sw) (∑ σ ∈ univ \ EulerSum.newest197 d,
          NormedSpace.exp (τ • cSum (j:=d+3) Mm)
            (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x))))) := by
  have hf : allFlow (flowMat Mm τ) (oldIns A x.ofLp)=((((d+3).factorial:ℝ))⁻¹) •
      (∑ σ ∈ univ \ EulerSum.newest197 d,NormedSpace.exp (τ • cSum (j:=d+3) Mm)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x))).ofLp := by
    funext t
    simp only [WithLp.ofLp_sum,Finset.sum_apply,exp_cSum_genFlow,Pi.smul_apply,smul_eq_mul,allFlow,
      Tensor.genFlow,oldIns]
    simp only [insJ_rise,mul_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun s _ => ?_
    rw [show (fun l => riseTenL σ dd l x)=riseTen x.ofLp σ dd from funext fun l => rfl,insJ_rise]
    ring
  set W := ∑ σ ∈ univ \ EulerSum.newest197 d,NormedSpace.exp (τ • cSum (j:=d+3) Mm)
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l x)) with hW
  have hSF : allFlow (Sw*flowMat Mm τ) (oldIns A x.ofLp)=((((d+3).factorial:ℝ))⁻¹) •
      (prodOp (fun _ => Sw) W).ofLp := by
    have e : allFlow (Sw*flowMat Mm τ) (oldIns A x.ofLp)=
        (prodOp (fun _ => Sw) (prodOp (fun _ => flowMat Mm τ) (WithLp.toLp 2 (oldIns A x.ofLp)))).ofLp := by
      rw [← ContinuousLinearMap.comp_apply,prodOp_comp]; rfl
    have e2 : prodOp (fun _ => flowMat Mm τ) (WithLp.toLp 2 (oldIns A x.ofLp))=
        WithLp.toLp 2 (allFlow (flowMat Mm τ) (oldIns A x.ofLp)) := rfl
    rw [e,e2,hf,show (WithLp.toLp 2 ((((d+3).factorial:ℝ))⁻¹ • W.ofLp) : Ten JS (d+3))=
      ((((d+3).factorial:ℝ))⁻¹) • W from rfl,map_smul]
    rfl
  have hl : slotSym (slotReturnColumn A (allFlow (Sw*flowMat Mm τ) (oldIns A x.ofLp)))=
      ((((d+3).factorial:ℝ))⁻¹) • (symL (d+1) (retL A d (prodOp (fun _ => Sw) W))).ofLp := by
    rw [hSF,sym_ret_smul]; rfl
  rw [prodOp_exp]
  ext t
  have h := desc_rise_gen A (Sw*flowMat Mm τ) d x hx
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,h,hl]
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- **The time average of the weighted old part** (`old_part_int` with the weight `S`). -/
theorem old_part_int_S (A : Matrix IS IS ℝ) (Sw Mm : Matrix JS JS ℝ) (d : ℕ) (dd : JS) (x : ℝ → Ten JS (d+1))
    (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp) (wt : ℝ → ℝ) (hwt : Continuous wt) (N : ℝ)
    {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hB : ∀ σ ∈ univ \ EulerSum.newest197 d,√(∑ t,slotReturnColumn A (prodOp (fun _ => Sw) (∫ t in (0)..N,wt t •
      NormedSpace.exp (t • cSum (j:=d+3) Mm) (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l)
        (fun l => riseTenL σ dd l (x t))))).ofLp t^2) ≤ Bd) :
    ‖∫ t in (0)..N,wt t • (descL A d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) Mm) (riseL A d (x t))))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer A (Sw*flowMat Mm t)) (Sw*flowMat Mm t) (x t).ofLp))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*Bd := by
  set c := (((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2
  set E := fun (σ : Equiv.Perm (Fin (d+3))) (t : ℝ) => NormedSpace.exp (t • cSum (j:=d+3) Mm)
    (insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l) (fun l => riseTenL σ dd l (x t)))
  have hE : ∀ σ,Continuous fun t => wt t • E σ t := fun σ => by
    have hI : Continuous fun t => insJ (riseSlots σ) dd (fun _ l => energyPositionRow A l)
        (fun l => riseTenL σ dd l (x t)) := by
      unfold insJ
      exact continuous_finset_sum _ fun l _ => (ContinuousLinearMap.continuous _).comp
        ((ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
          ((riseTenL σ dd l).continuous.comp hx)))
    exact hwt.smul ((FiniteMin.exp_cont _).clm_apply hI)
  set L := symL (d+1) ∘L retL A d ∘L prodOp (fun _ => Sw)
  have hsplit : ∀ t,wt t • (descL A d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) Mm) (riseL A d (x t))))+
      (6:ℝ) • WithLp.toLp 2 (tOp (newKer A (Sw*flowMat Mm t)) (Sw*flowMat Mm t) (x t).ofLp))=
        (-(c/((d+3).factorial:ℝ))) • L (∑ σ ∈ univ \ EulerSum.newest197 d,wt t • E σ t) := fun t => by
    rw [old_split_S A Sw Mm t d dd (x t) (hsym t),← Finset.smul_sum,map_smul,smul_comm]
    rfl
  simp_rw [hsplit]
  rw [intervalIntegral.integral_smul,L.intervalIntegral_comp_comm
      ((continuous_finset_sum _ fun σ _ => hE σ).intervalIntegrable _ _),
    intervalIntegral.integral_finset_sum fun σ _ => (hE σ).intervalIntegrable _ _,norm_smul,map_sum]
  have hf : (0:ℝ)<((d+3).factorial:ℝ) := by exact_mod_cast (d+3).factorial_pos
  have hc : 0 ≤ c := by positivity
  rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hc hf.le)]
  have hcard : ((univ \ EulerSum.newest197 d).card:ℝ) ≤ ((d+3).factorial:ℝ) := by
    have := card_le_univ (univ \ EulerSum.newest197 d)
    rw [Fintype.card_perm,Fintype.card_fin] at this
    exact_mod_cast this
  calc c/((d+3).factorial:ℝ)*‖∑ σ ∈ univ \ EulerSum.newest197 d,L (∫ t in (0)..N,wt t • E σ t)‖
      ≤ c/((d+3).factorial:ℝ)*∑ σ ∈ univ \ EulerSum.newest197 d,Bd := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun σ hσ => ?_)
        refine (norm_symL_le _ _).trans ?_
        exact (norm_retL A d _).le.trans (hB σ hσ)
    _ = c/((d+3).factorial:ℝ)*(((univ \ EulerSum.newest197 d).card:ℝ)*Bd) := by
        rw [sum_const,nsmul_eq_mul]
    _ ≤ c/((d+3).factorial:ℝ)*(((d+3).factorial:ℝ)*Bd) := by gcongr
    _ = c*Bd := by field_simp


end Site

section Offsets
open FiniteMin
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The coefficient of `w` on the physical column `(q,l)` (`phys_expand`). -/
def physCoef (B : Matrix I I ℝ) (w : J → ℝ) (q : Bool) (l : I) : ℝ :=
  if q then w (Sum.inr l) else (B *ᵥ fun u => w (Sum.inl u)) l

/-- The coefficient of `w` on the column at offset `δ` from `i`. -/
def offCoef (B : Matrix I I ℝ) (w : J → ℝ) (i : I) (m : Bool × Off n M) : ℝ :=
  (offMap m.2 i).elim 0 (physCoef B w m.1)

/-- **The expansion in physical columns summed with the offsets**:
`w=∑_{(q,δ)}β_{q,δ}(i)\,\mathrm{offCol}(q,δ)(i)`. -/
theorem off_expand (B : Matrix I I ℝ) (hB : Bᵀ=B) (hinv : B*B⁻¹=1) (w : J → ℝ) (i : I) :
    w=∑ m : Bool × Off n M,offCoef B w i m • offCol B m.1 (offMap m.2) i := by
  have hsp : ∀ f : Bool × Off n M → J → ℝ,∑ m,f m=∑ δ,f (true,δ)+∑ δ,f (false,δ) := fun f => by
    rw [Fintype.sum_prod_type (f:=f),Fintype.sum_bool]
  rw [hsp]
  conv_lhs => rw [phys_expand B hB hinv w]
  funext x
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have key : ∀ (q : Bool) (c : I → ℝ),(∀ l,physCoef B w q l=c l) →
      ∑ l,c l*EulerSum.lagRow44 B q l x=∑ δ : Off n M,offCoef B w i (q,δ)*offCol B q (offMap δ) i x := by
    intro q c hc
    rw [sum_cover (fun (δ : Off n M) (i' : I) => offMap δ i') (fun i' l => offMap_cover i' l) i]
    · refine sum_congr rfl fun δ _ => ?_
      simp only [offCoef,offCol]
      cases h : offMap δ i with
      | none => simp
      | some l => simp [Option.elim,hc,EulerSum.lagRow44]
  rw [key false _ (fun l => by simp [physCoef]),key true _ (fun l => by simp [physCoef]),add_comm]

theorem offCoef_le (B : Matrix I I ℝ) (w : J → ℝ) (i : I) {Cs μ : ℝ} (hCs : 0 ≤ Cs)
    (hloc : ∀ q l,|physCoef B w q l| ≤ Cs*Real.exp (-(μ*slabDistance i l))) (m : Bool × Off n M) :
    |offCoef B w i m| ≤ Cs*Real.exp (-μ*(offLen m.2:ℝ)) := by
  unfold offCoef
  cases h : offMap m.2 i with
  | none => simp; positivity
  | some l =>
      simp only [Option.elim]
      have := hloc m.1 l
      rwa [offMap_dist h,← neg_mul] at this

theorem offCoef_sum {Cs μ : ℝ} (hCs : 0 ≤ Cs) (hμ : 0<μ) :
    ∑ m : Bool × Off n M,Cs*Real.exp (-μ*(offLen m.2:ℝ)) ≤ 2*Cs*(2*(1+1/μ))^3 := by
  rw [Fintype.sum_prod_type (f:=fun m : Bool × Off n M => Cs*Real.exp (-μ*(offLen m.2:ℝ))),Fintype.sum_bool,
    ← mul_sum]
  have := offLen_sum (n:=n) (M:=M) hμ
  nlinarith

end Offsets

section Slab
open Matrix FiniteMin
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **The weighted old part on the slab** (le:dir-return, second line): with the rows `S^*a_i`
expanded in physical columns `∑_mβ_m(i)\,\mathrm{offCol}(p_m,τ_m)(i)`, `|β_m|≤b_m`, the weighted old
part costs `(max 1 c_S)^{d+3}(∑_mb_m)^3` times the unweighted bound of `old_part_slab`. -/
theorem old_part_slab_S (hn : 0<n) {d : ℕ} (dd : J)
    {C N Ut R B : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hNT : N ≤ T) (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A)
    {Sw : Matrix J J ℝ} {cS : ℝ} (hS : ‖Sw‖ ≤ cS)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (pm : Λ → Bool) (τm : Λ → I → Option I) (hτm : ∀ m,OptInj (τm m))
    (β : Λ → I → ℝ) (b : Λ → ℝ) (hb : ∀ m,0 ≤ b m) (hβ : ∀ m i,|β m i| ≤ b m)
    (hexp : ∀ i,Swᵀ *ᵥ energyPositionRow (U)⁻¹ i=∑ m,β m i • offCol U (pm m) (τm m) i) :
    ‖∫ t in (0)..N,wt t • (descL (U)⁻¹ d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (riseL (U)⁻¹ d (x t))))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer (U)⁻¹ (Sw*flowMat (D)ᵀ t)) (Sw*flowMat (D)ᵀ t) (x t).ofLp))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*((max 1 cS)^(d+3)*((∑ m,b m)^3*
      (√(physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))+
        √(physRowConst ν)*(physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut))))) := by
  have hN : 0 ≤ N := hU.trans hUN
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have := EulerSum.delay193_pos hU
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hP := physRowConst_nonneg ν
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  have hmx : 0 ≤ (max 1 cS)^(d+3) := by positivity
  have hbs : 0 ≤ ∑ m,b m := sum_nonneg fun m _ => hb m
  refine old_part_int_S (U)⁻¹ Sw (D)ᵀ d dd x hx hsym wt hwt N (by positivity) fun σ hσ => ?_
  have hσ' : EulerSum.hasOld197 σ := by
    simpa [EulerSum.newest197] using hσ
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  rw [return_read_sq,show (WithLp.toLp 2 (prodOp (fun _ => Sw) Y).ofLp : Ten J (d+3))=prodOp (fun _ => Sw) Y from rfl]
  have h1 := read3_prodOp (firstThree d) (firstThree_inj d) dd (fun _ i => energyPositionRow (U)⁻¹ i) hS Y
  have h2 := read3_expand (firstThree d) (firstThree_inj d) (fun k i => Swᵀ *ᵥ energyPositionRow (U)⁻¹ i)
    (fun _ m i => β m i) (fun _ m i => offCol U (pm m) (τm m) i) (fun _ m => b m) (fun _ i => hexp i)
    (fun _ m => hb m) (fun _ m i => hβ m i) Y
  calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun _ i => energyPositionRow (U)⁻¹ i)
        (prodOp (fun _ => Sw) Y) q^2)
      ≤ √(((max 1 cS)^(d+3))^2*∑ q,read3 (firstThree d) (firstThree_inj d)
          (fun k i => Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) Y q^2) := Real.sqrt_le_sqrt h1
    _ = (max 1 cS)^(d+3)*√(∑ q,read3 (firstThree d) (firstThree_inj d)
          (fun k i => Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) Y q^2) := by
        rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hmx]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hmx
        have e3 : (∑ m,b m)^3=∑ μ : Fin 3 → Λ,∏ k,b (μ k) := by
          rw [← Fintype.piFinset_univ,← Finset.prod_univ_sum,prod_const,card_univ,Fintype.card_fin]
        rw [e3,sum_mul]
        exact sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left
          (rc_old_sigma_gen hν hε hs hn σ hσ' dd hc hU hUN hR hNB decay hCl hμ hκ hloc x hx wt hwt hw1 hX hA hNT hTw
            (fun k => pm (μ k)) (fun k => τm (μ k)) (fun k => hτm (μ k)))
          (prod_nonneg fun k _ => hb _)


/-- **The weighted old part with a local weight**: if the rows `S^Ta_i` have physical coefficients
`|·|≤C_Se^{-μ_S|i-l|}`, the weighted old part costs `(max 1 c_S)^{d+3}(2C_S(2(1+1/μ_S))^3)^3` times
the unweighted bound. -/
theorem old_part_slab_loc (hn : 0<n) {d : ℕ} (dd : J)
    {C N Ut R B : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (hsym : ∀ t,SlotSymmetric (x t).ofLp)
    (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Set.Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Set.Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hNT : N ≤ T) (hTw : ∀ t ∈ Set.Icc 0 N,TwoRd hν hε hs (x t) T A)
    {Sw : Matrix J J ℝ} {cS Cs μs : ℝ} (hS : ‖Sw‖ ≤ cS) (hCs : 0 ≤ Cs) (hμs : 0<μs)
    (hSloc : ∀ i q l,|physCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) q l| ≤ Cs*Real.exp (-(μs*slabDistance i l))) :
    ‖∫ t in (0)..N,wt t • (descL (U)⁻¹ d (prodOp (fun _ => Sw) (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (riseL (U)⁻¹ d (x t))))+
        (6:ℝ) • WithLp.toLp 2 (tOp (newKer (U)⁻¹ (Sw*flowMat (D)ᵀ t)) (Sw*flowMat (D)ᵀ t) (x t).ofLp))‖ ≤
      ((((d+3).factorial:ℝ)/((d+1).factorial:ℝ))*((d:ℝ)+1)^2)*((max 1 cS)^(d+3)*((2*Cs*(2*(1+1/μs))^3)^3*
      (√(physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))+
        √(physRowConst ν)*(physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut))))) := by
  have hUs : (U)ᵀ=U := energy_root_symm hν hε hs
  have hinv : U*(U)⁻¹=1 :=
    mul_nonsing_inv _ ((U).isUnit_iff_isUnit_det.mp (physical_energy_root_posDef hν zero_le_one hε hs).isUnit)
  have hN : 0 ≤ N := hU.trans hUN
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
  have := EulerSum.delay193_pos hU
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hP := physRowConst_nonneg ν
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  have h := old_part_slab_S hν hε hs hn dd hc hU hUN hR hNB decay hCl hμ hκ hloc x hx hsym wt hwt hw1 hX hA hNT hTw hS
    (Λ:=Bool × Off n M) (fun m => m.1) (fun m => offMap m.2) (fun m => offMap_inj m.2)
    (fun m i => offCoef U (Swᵀ *ᵥ energyPositionRow (U)⁻¹ i) i m) (fun m => Cs*Real.exp (-μs*(offLen m.2:ℝ)))
    (fun m => by positivity) (fun m i => offCoef_le U _ i hCs (hSloc i) m)
    (fun i => off_expand U hUs hinv _ i)
  refine h.trans ?_
  have hbs := offCoef_sum (n:=n) (M:=M) hCs hμs
  have hb0' : 0 ≤ ∑ m : Bool × Off n M,Cs*Real.exp (-μs*(offLen m.2:ℝ)) := sum_nonneg fun m _ => by positivity
  gcongr

end Slab

end SlabHeat3D
