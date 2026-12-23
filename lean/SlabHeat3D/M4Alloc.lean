import SlabHeat3D.M4RiseSq

/-!
# M4: the allocation of insertions after the last rise

growing.tex, proof of le:gr-identities: "Below `U_*`, a term with `l'≥1` insertions in the
current interval gains `U_*/n`", and proof of le:gr-sum: "in the last interval only the
allocation without insertions gives the main term". When the insertion `𝒫` commutes with the
level generator `A` (growing.tex after (gr-P), `grP_comm`), the `l'` insertions made after the
last rise at time `u` give exactly the factor `(b_0(r-u))^{l'}/l'!` (le:gr-coarse):
`Z_{i+1,l}(r)=∑_{l'≤l}∫_0^r((b_0(r-u))^{l'}/l'!)e^{(r-u)A}𝒫^{l'}R_iZ_{i,l-l'}(u)du`
(`recZ_alloc`).

The repeated integral is the Cauchy formula `∫_0^rJ_m(u)du=J_{m+1}(r)` for
`J_m(r)=∫_0^r(r-v)^m/m!·h(v)dv` (`kerJ_int`), by integration by parts (`kerJ_parts`).
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set Finset

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- `J_m(r)=∫_0^r(r-v)^m/m!·h(v)dv`. -/
noncomputable def kerJ (m : ℕ) (h : ℝ → V) (r : ℝ) : V :=
  ∫ v in (0)..r,((r-v)^m/(m.factorial:ℝ)) • h v

/-- The primitive `∫_0^uh`. -/
noncomputable def prim (h : ℝ → V) (u : ℝ) : V := ∫ v in (0)..u,h v

theorem prim_deriv {h : ℝ → V} (hh : Continuous h) (x : ℝ) : HasDerivAt (prim h) (h x) x :=
  (hh.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem prim_cont {h : ℝ → V} (hh : Continuous h) : Continuous (prim h) :=
  continuous_iff_continuousAt.2 fun x => (prim_deriv hh x).continuousAt

theorem kerJ_zero (h : ℝ → V) : kerJ 0 h=prim h := by
  funext r; simp [kerJ,prim]

/-- **Integration by parts**: `J_{m+1}[h]=J_m[∫h]`. -/
theorem kerJ_parts {h : ℝ → V} (hh : Continuous h) (m : ℕ) (r : ℝ) :
    kerJ (m+1) h r=kerJ m (prim h) r := by
  have hf : (0:ℝ)<((m+1).factorial:ℝ) := by exact_mod_cast (m+1).factorial_pos
  have hf' : (0:ℝ)<(m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  set u : ℝ → ℝ := fun x => (r-x)^(m+1)/((m+1).factorial:ℝ)
  set u' : ℝ → ℝ := fun x => -((r-x)^m/(m.factorial:ℝ))
  have hu : ∀ x,HasDerivAt u (u' x) x := fun x => by
    have h1 := ((hasDerivAt_id x).const_sub r).pow (m+1)
    have h2 := h1.div_const ((m+1).factorial:ℝ)
    convert h2 using 1
    simp only [u',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,id]
    field_simp
  have hcu : Continuous u := by fun_prop
  have hcu' : Continuous u' := by fun_prop
  have e := integral_smul_deriv_eq_deriv_smul_of_hasDerivAt (a:=0) (b:=r) hcu.continuousOn
    (prim_cont hh).continuousOn (fun x _ => hu x) (fun x _ => prim_deriv hh x)
    (hcu'.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
  have h0 : prim h 0=0 := by simp [prim]
  have hr : u r=0 := by simp [u]
  simp only [hr,h0,zero_smul,smul_zero,sub_zero,zero_sub,u',neg_smul,integral_neg,neg_neg] at e
  exact e

theorem kerJ_cont {h : ℝ → V} (hh : Continuous h) (m : ℕ) : Continuous (kerJ m h) := by
  induction m generalizing h with
  | zero => rw [kerJ_zero]; exact prim_cont hh
  | succ m ih =>
      have : kerJ (m+1) h=kerJ m (prim h) := funext (kerJ_parts hh m)
      rw [this]; exact ih (prim_cont hh)

/-- **The Cauchy formula for repeated integrals**: `∫_0^rJ_m(u)du=J_{m+1}(r)`. -/
theorem kerJ_int {h : ℝ → V} (hh : Continuous h) (m : ℕ) (r : ℝ) :
    ∫ u in (0)..r,kerJ m h u=kerJ (m+1) h r := by
  induction m generalizing h with
  | zero =>
      rw [kerJ_parts hh 0,kerJ_zero,kerJ_zero]; rfl
  | succ m ih =>
      have e : kerJ (m+1) h=kerJ m (prim h) := funext (kerJ_parts hh m)
      rw [e,ih (prim_cont hh),kerJ_parts hh (m+1)]

variable (A P : V →L[ℝ] V) (b0 : ℝ)

/-- **`l'` insertions after a rise at time `u`**: `∫_0^r((b_0(r-u))^{l'}/l'!)e^{(r-u)A}𝒫^{l'}g(u)du`. -/
noncomputable def alloc (m : ℕ) (g : ℝ → V) (r : ℝ) : V :=
  ∫ u in (0)..r,((b0*(r-u))^m/(m.factorial:ℝ)) • NormedSpace.exp ((r-u) • A) ((P^m) (g u))

variable {A P}

theorem alloc_eq (hAP : Commute A P) {g : ℝ → V} (hg : Continuous g) (m : ℕ) (r : ℝ) :
    alloc A P b0 m g r=NormedSpace.exp (r • A) ((P^m) (b0^m • kerJ m (fun v => NormedSpace.exp ((-v) • A) (g v)) r)) := by
  set L : V →L[ℝ] V := NormedSpace.exp (r • A)*P^m
  have hPe : ∀ s : ℝ,Commute (P^m) (NormedSpace.exp (s • A)) := fun s =>
    ((hAP.symm.smul_right s).exp_right).pow_left m
  have hh : Continuous fun v => NormedSpace.exp ((-v) • A) (g v) :=
    ((exp_cont A).comp continuous_neg).clm_apply hg
  have e : ∀ u,((b0*(r-u))^m/(m.factorial:ℝ)) • NormedSpace.exp ((r-u) • A) ((P^m) (g u))=
      L (b0^m • (((r-u)^m/(m.factorial:ℝ)) • NormedSpace.exp ((-u) • A) (g u))) := fun u => by
    have hx : NormedSpace.exp ((r-u) • A)=NormedSpace.exp (r • A)*NormedSpace.exp ((-u) • A) :=
      (exp_mul_neg A r u).symm
    have hc := congrArg (fun T : V →L[ℝ] V => T (g u)) (hPe (-u)).eq
    simp only [ContinuousLinearMap.mul_apply] at hc
    simp only [L,hx,ContinuousLinearMap.mul_apply,map_smul,hc,smul_smul]
    congr 1; rw [mul_pow]; ring
  have hcont : Continuous fun u : ℝ => b0^m • (((r-u)^m/(m.factorial:ℝ)) • NormedSpace.exp ((-u) • A) (g u)) :=
    continuous_const.smul ((((continuous_const.sub continuous_id).pow m).div_const _).smul hh)
  simp only [alloc,e]
  rw [L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 r),intervalIntegral.integral_smul]
  rfl

theorem alloc_cont (hAP : Commute A P) {g : ℝ → V} (hg : Continuous g) (m : ℕ) : Continuous (alloc A P b0 m g) := by
  have hh : Continuous fun v => NormedSpace.exp ((-v) • A) (g v) :=
    ((exp_cont A).comp continuous_neg).clm_apply hg
  have : alloc A P b0 m g=fun r => NormedSpace.exp (r • A) ((P^m) (b0^m • kerJ m (fun v => NormedSpace.exp ((-v) • A) (g v)) r)) :=
    funext (alloc_eq b0 hAP hg m)
  rw [this]
  exact (exp_cont A).clm_apply ((P^m).continuous.comp ((kerJ_cont hh m).const_smul _))

theorem alloc_zero {g : ℝ → V} (hg : Continuous g) (r : ℝ) : alloc A P b0 0 g r=duh A g r := by
  rw [duh_eq _ hg]; simp [alloc]

/-- **One more insertion**: `alloc_{m+1}g=duh(A,b_0𝒫\,alloc_mg)`. -/
theorem alloc_succ (hAP : Commute A P) {g : ℝ → V} (hg : Continuous g) (m : ℕ) (r : ℝ) :
    alloc A P b0 (m+1) g r=duh A (fun u => b0 • P (alloc A P b0 m g u)) r := by
  set h := fun v => NormedSpace.exp ((-v) • A) (g v)
  have hh : Continuous h := ((exp_cont A).comp continuous_neg).clm_apply hg
  have hPe : ∀ s : ℝ,Commute P (NormedSpace.exp (s • A)) := fun s => (hAP.symm.smul_right s).exp_right
  have hinv : ∀ (u : ℝ) (W : V),NormedSpace.exp ((-u) • A) (P (NormedSpace.exp (u • A) W))=P W := fun u W => by
    have hc := congrArg (fun T : V →L[ℝ] V => T W) (hPe u).eq
    simp only [ContinuousLinearMap.mul_apply] at hc
    have h1 := exp_mul_neg A (-u) (-u)
    rw [neg_neg,sub_self,zero_smul,NormedSpace.exp_zero] at h1
    rw [hc,← ContinuousLinearMap.mul_apply,h1]; rfl
  have e : ∀ u,NormedSpace.exp ((-u) • A) (b0 • P (alloc A P b0 m g u))=(P^(m+1)) (b0^(m+1) • kerJ m h u) := fun u => by
    rw [alloc_eq b0 hAP hg m u,map_smul,map_smul,hinv,pow_succ',ContinuousLinearMap.mul_apply,map_smul,map_smul,
      smul_smul,pow_succ',map_smul]
  simp only [duh,e]
  rw [(P^(m+1)).intervalIntegral_comp_comm (((kerJ_cont hh m).const_smul _).intervalIntegrable _ _),
    intervalIntegral.integral_smul,kerJ_int hh m r,alloc_eq b0 hAP hg (m+1) r]

theorem duh_sum (A : V →L[ℝ] V) {ι : Type*} (s : Finset ι) {F : ι → ℝ → V} (hF : ∀ k,Continuous (F k)) (r : ℝ) :
    duh A (fun u => ∑ k ∈ s,F k u) r=∑ k ∈ s,duh A (F k) r := by
  rw [duh_eq _ (continuous_finset_sum _ fun k _ => hF k)]
  simp only [map_sum]
  have hc : ∀ k,Continuous fun u : ℝ => NormedSpace.exp ((r-u) • A) (F k u) := fun k =>
    ((exp_cont A).comp (continuous_const.sub continuous_id)).clm_apply (hF k)
  rw [intervalIntegral.integral_finset_sum (f:=fun k u => NormedSpace.exp ((r-u) • A) (F k u))
    fun k _ => (hc k).intervalIntegrable _ _]
  exact sum_congr rfl fun k _ => (duh_eq _ (hF k) r).symm

section rec
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src : ℝ → E 0}

/-- **The allocation formula along the recursion** (le:gr-coarse, le:gr-identities): with
`𝒫_{i+1}` commuting with `A_{i+1}`,
`Z_{i+1,l}(r)=∑_{l'≤l}∫_0^r((b_0(r-u))^{l'}/l'!)e^{(r-u)A}𝒫^{l'}R_iZ_{i,l-l'}(u)du`. -/
theorem recZ_alloc (hs : Continuous src) (i : ℕ) (hc : Commute (A (i+1)) (Pc (i+1))) (l : ℕ) (r : ℝ) :
    recZ A Pc Rs b0 src (i+1) l r=∑ m ∈ range (l+1),
      alloc (A (i+1)) (Pc (i+1)) b0 m (fun u => Rs i (recZ A Pc Rs b0 src i (l-m) u)) r := by
  have cg : ∀ k,Continuous fun u => Rs i (recZ A Pc Rs b0 src i k u) := fun k =>
    (Rs i).continuous.comp (recZ_cont A Pc Rs b0 hs i k)
  induction l generalizing r with
  | zero =>
      rw [recZ_succ_zero,sum_range_one,alloc_zero _ (cg 0)]
  | succ l ih =>
      have ih' : recZ A Pc Rs b0 src (i+1) l=fun u => ∑ m ∈ range (l+1),
          alloc (A (i+1)) (Pc (i+1)) b0 m (fun u => Rs i (recZ A Pc Rs b0 src i (l-m) u)) u := funext ih
      rw [recZ_succ_succ A Pc Rs b0 hs,ih',sum_range_succ',alloc_zero _ (cg _)]
      have es : (fun u => b0 • Pc (i+1) (∑ m ∈ range (l+1),
          alloc (A (i+1)) (Pc (i+1)) b0 m (fun u => Rs i (recZ A Pc Rs b0 src i (l-m) u)) u))=
          fun u => ∑ m ∈ range (l+1),b0 • Pc (i+1)
            (alloc (A (i+1)) (Pc (i+1)) b0 m (fun u => Rs i (recZ A Pc Rs b0 src i (l-m) u)) u) :=
        funext fun u => by rw [map_sum,Finset.smul_sum]
      rw [es,duh_sum _ _ (F:=fun m u => b0 • Pc (i+1)
          (alloc (A (i+1)) (Pc (i+1)) b0 m (fun u => Rs i (recZ A Pc Rs b0 src i (l-m) u)) u))
        (fun m => ((Pc (i+1)).continuous.comp (alloc_cont b0 hc (cg _) m)).const_smul b0)]
      refine Eq.trans (add_comm _ _) (congrArg₂ (·+·) ?_ (by rw [Nat.sub_zero]))
      refine sum_congr rfl fun m hm => ?_
      rw [alloc_succ b0 hc (cg _)]
      have : l+1-(m+1)=l-m := by omega
      rw [this]

end rec

end SlabHeat3D.FiniteMin
