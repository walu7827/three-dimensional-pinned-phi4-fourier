import SlabHeat3D.M4PeriodicLocality
import SlabHeat3D.M4OffNorm
import SlabHeat3D.M4GrLayerFree
import SlabHeat3D.M4ReadOne

/-!
# M4: le:gr-cost for the bare periodic propagation

growing.tex, le:gr-cost: "For `0≤t≤2H`, `‖U(t)‖_off≤C(1+H)^C`, and the same holds
for bare periodic propagation in both time directions." Proof: "The entries are
at most one, and the exponential locality of the one-leg propagation gives
`|U(t)_{x,x+z}|≤Ce^{Ct-c|z|}`. Sum separately inside and outside distance
`C'(1+t)`."

The bare periodic one-leg generator is `J=C_{per}^T`, `C_{per}=((0,R),(-R,0))`,
`R=√K_{per}`. It is skew, so `e^{tJ}` is an isometry for every real `t`
(`perMat_le_one`); `R` is exponentially local in the torus metric
(`bare_root_decay`), hence so is `e^{tJ}` with rate `e^{|t|κ}` (`per_locality`).
The offset norm (offsets in the slab, zero outside it) is then summed with the
torus length of each offset, each torus displacement arising from at most two
slab offsets (`perLen_sum`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The bare periodic one-leg generator `J`. -/
def perGen (ν : ℝ) (n M : ℕ) [NeZero M] : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (freeDrift (bareRoot ν n M))ᵀ

/-- The matrix of the bare periodic propagation `e^{tJ}`. -/
def perMat (ν : ℝ) (n M : ℕ) [NeZero M] (t : ℝ) : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  fun b c => FiniteMin.mflow (perGen ν n M) t (Pi.single c 1) b

theorem bareRoot_symm (hν : 0<ν) : (bareRoot ν n M)ᵀ=bareRoot ν n M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (bare_root_positive (n:=n) (M:=M) hν).isHermitian.eq

theorem perGen_skew (hν : 0<ν) : perGen ν n M+(perGen ν n M)ᵀ=0 := by
  unfold perGen freeDrift
  rw [transpose_transpose,fromBlocks_transpose,fromBlocks_add]
  simp [bareRoot_symm hν]

theorem mflow_neg (A : Matrix J J ℝ) (t : ℝ) : FiniteMin.mflow A t=FiniteMin.mflow (-A) (-t) := by
  unfold FiniteMin.mflow
  congr 1
  have : LinearMap.toContinuousLinearMap (-A).mulVecLin=-LinearMap.toContinuousLinearMap A.mulVecLin := by
    ext v i; simp [neg_mulVec]
  rw [this,neg_smul_neg]

theorem mflow_skew_contract {A : Matrix J J ℝ} (hA : A+Aᵀ=0) (t : ℝ) (c : J → ℝ) :
    FiniteMin.mflow A t c ⬝ᵥ FiniteMin.mflow A t c ≤ c ⬝ᵥ c := by
  have h0 : ∀ B : Matrix J J ℝ,B+Bᵀ=0 → B+Bᵀ=-2 • diagonal (0 : J → ℝ) := by
    intro B hB; rw [hB]; simp
  rcases le_total 0 t with ht|ht
  · exact FiniteMin.mflow_contract A 0 (h0 A hA) (fun _ => le_rfl) ht c
  · rw [mflow_neg]
    have hA' : -A+(-A)ᵀ=0 := by rw [transpose_neg,← neg_add,hA,neg_zero]
    exact FiniteMin.mflow_contract (-A) 0 (h0 _ hA') (fun _ => le_rfl) (by linarith) c

/-- **The entries of `e^{tJ}` are at most one**, for every real `t`. -/
theorem perMat_le_one (hν : 0<ν) (t : ℝ) (b c : J) : |perMat ν n M t b c| ≤ 1 := by
  have h := mflow_skew_contract (perGen_skew (n:=n) (M:=M) hν) t (Pi.single c 1)
  set v := FiniteMin.mflow (perGen ν n M) t (Pi.single c 1)
  have h1 : (Pi.single c (1:ℝ)) ⬝ᵥ (Pi.single c 1)=1 := by
    rw [dotProduct_single,Pi.single_eq_same,mul_one]
  have h2 : v b^2 ≤ v ⬝ᵥ v := by
    unfold dotProduct
    rw [sq]
    exact single_le_sum (f:=fun x => v x*v x) (fun x _ => mul_self_nonneg _) (mem_univ b)
  have : v b^2 ≤ 1 := by linarith
  show |v b| ≤ 1
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- The torus distance between energy coordinates. -/
def torusDist (a b : J) : ℝ := torusSteps (coordSite a) (coordSite b)

theorem torusDist_self (a : J) : torusDist a a=0 := by simp [torusDist,torusSteps_self]

theorem torusDist_tri (a b c : J) : torusDist a c ≤ torusDist a b+torusDist b c := by
  unfold torusDist; exact_mod_cast torusSteps_tri _ _ _

theorem torus_exp_sum (i : I) {s : ℝ} (hs : 0<s) :
    ∑ j : I,Real.exp (-s*torusSteps i j) ≤ (2*(1+1/s))^3 := by
  have e : ∑ j : I,Real.exp (-s*torusSteps i j)=∑ x : I,Real.exp (-s*tnorm x) :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => rfl)
  rw [e]
  let f := fun m : ℤ => Real.exp (-s*m.natAbs)
  have a := displacement_sum (fun k : Fin (n+1) => (zN k).valMinAbs)
    (fun _ _ h => ZMod.injective_valMinAbs (n:=n+1) h) hs
  have b := displacement_sum (fun k : ZMod M => k.valMinAbs) (fun _ _ h => ZMod.injective_valMinAbs h) hs
  have e2 : ∑ x : I,Real.exp (-s*tnorm x)=
      (∑ k : Fin (n+1),f (zN k).valMinAbs)*((∑ k : ZMod M,f k.valMinAbs)*(∑ k : ZMod M,f k.valMinAbs)) := by
    simp only [Fintype.sum_prod_type,tnorm,Nat.cast_add,mul_add,Real.exp_add,f]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [e2]
  calc _ ≤ (2*(1+1/s))*((2*(1+1/s))*(2*(1+1/s))) :=
        mul_le_mul a (mul_le_mul b b (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- **Exponential locality of the bare periodic propagation**, in both time
directions, uniformly in `n,M`. -/
theorem per_locality (hν : 0<ν) :
    ∃ κ μ : ℝ,0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] (t : ℝ) (b c : SlabCoord (Site n M)),
      |perMat ν n M t b c| ≤ Real.exp (abs t*κ)*Real.exp (-(μ*torusDist b c)) := by
  obtain ⟨r,hr,L,hL,hdec⟩ := bare_root_decay hν
  set S := 2*(2*(1+1/(r/2)))^3
  refine ⟨L*S,r/2,by positivity,by positivity,?_⟩
  intro n M _ t b c
  set A := perGen ν n M
  have hent : ∀ a e : SlabCoord (Site n M),|A a e| ≤ L*Real.exp (-r*torusDist a e) := by
    intro a e
    have hR : ∀ i k : Site n M,|bareRoot ν n M i k| ≤ L*Real.exp (-r*torusSteps i k) := fun i k => hdec n M i k
    have hsym : ∀ i k : Site n M,(torusSteps i k:ℝ)=torusSteps k i := fun i k => by rw [torusSteps_symm]
    cases a with
    | inl i => cases e with
      | inl k => simp [A,perGen,freeDrift,transpose_apply]; positivity
      | inr k =>
        simp only [A,perGen,freeDrift,transpose_apply,fromBlocks_apply₂₁,neg_apply,abs_neg,torusDist,coordSite,
          Sum.elim_inl,Sum.elim_inr,id]
        rw [hsym]; exact hR k i
    | inr i => cases e with
      | inl k =>
        simp only [A,perGen,freeDrift,transpose_apply,fromBlocks_apply₁₂,torusDist,coordSite,
          Sum.elim_inl,Sum.elim_inr,id]
        rw [hsym]; exact hR k i
      | inr k => simp [A,perGen,freeDrift,transpose_apply]; positivity
  have hrow : ∀ B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,(∀ a e,|B a e|=|A a e|) →
      ∀ a,∑ e,abs (B a e)*Real.exp (r/2*torusDist a e) ≤ L*S := by
    intro B hB a
    have hsum : ∑ e : SlabCoord (Site n M),Real.exp (-(r/2)*torusDist a e) ≤ S := by
      rw [Fintype.sum_sum_type]
      have h := torus_exp_sum (n:=n) (M:=M) (coordSite a) (show 0<r/2 by positivity)
      simp only [torusDist,coordSite,Sum.elim_inl,Sum.elim_inr,id] at h ⊢
      simp only [S]; linarith
    calc ∑ e,abs (B a e)*Real.exp (r/2*torusDist a e)
        ≤ ∑ e,L*Real.exp (-(r/2)*torusDist a e) := by
          refine sum_le_sum fun e _ => ?_
          rw [hB]
          refine (mul_le_mul_of_nonneg_right (hent a e) (Real.exp_pos _).le).trans (le_of_eq ?_)
          rw [mul_assoc,← Real.exp_add]
          congr 2; ring
      _ = L*∑ e,Real.exp (-(r/2)*torusDist a e) := by rw [← mul_sum]
      _ ≤ L*S := mul_le_mul_of_nonneg_left hsum hL.le
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact exp_entry_le torusDist torusDist_self torusDist_tri (by positivity) A (by positivity)
      (hrow A fun _ _ => rfl) ht b c
  · rw [abs_of_nonpos ht]
    have e : perMat ν n M t b c=FiniteMin.mflow (-A) (-t) (Pi.single c 1) b := by
      unfold perMat; rw [mflow_neg]
    rw [e]
    exact exp_entry_le torusDist torusDist_self torusDist_tri (by positivity) (-A) (by positivity)
      (hrow (-A) fun _ _ => by simp) (by linarith) b c

/-- The torus length of a slab offset. -/
def perLen (z : Off n M) : ℕ :=
  ((((z.1.val:ℤ)-n : ℤ) : ZMod (n+1))).valMinAbs.natAbs+z.2.1.valMinAbs.natAbs+z.2.2.valMinAbs.natAbs

theorem zN_val (x : Fin (n+1)) : zN x=((x.val:ℕ) : ZMod (n+1)) := (ZMod.natCast_zmod_val (n:=n+1) x).symm

theorem perLen_dist (x : I) (z : Off n M) (h : 0 ≤ (x.1.val:ℤ)+z.1.val-n ∧ (x.1.val:ℤ)+z.1.val-n ≤ n)
    (σ σ' : Bool) :
    torusDist (coordAt σ x) (coordAt σ' (offTarget x z h))=perLen z := by
  have hs : ∀ τ (w : I),coordSite (coordAt (n:=n) (M:=M) τ w)=w := by
    intro τ w; cases τ <;> rfl
  unfold torusDist
  rw [hs,hs]
  unfold torusSteps tnorm perLen offTarget
  congr 1
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.snd_add,add_sub_cancel_left]
  congr 3
  have e1 : zN ((⟨((x.1.val:ℤ)+z.1.val-n).toNat,by omega⟩ : Fin (n+1))-x.1)=
      zN ⟨((x.1.val:ℤ)+z.1.val-n).toNat,by omega⟩-zN x.1 := rfl
  rw [e1,zN_val,zN_val]
  simp only
  have : (((x.1.val:ℤ)+z.1.val-n).toNat : ℤ)=(x.1.val:ℤ)+z.1.val-n := Int.toNat_of_nonneg h.1
  rw [show ((((x.1.val:ℤ)+z.1.val-n).toNat : ℕ) : ZMod (n+1))=((((x.1.val:ℤ)+z.1.val-n).toNat : ℤ) : ZMod (n+1)) by
    push_cast; rfl,this]
  push_cast; ring

theorem perLen_sum {s : ℝ} (hs : 0<s) :
    ∑ z : Off n M,Real.exp (-s*perLen z) ≤ 2*(2*(1+1/s))^3 := by
  let f := fun m : ℤ => Real.exp (-s*m.natAbs)
  let g : Fin (2*n+1) → ZMod (n+1) × Bool := fun k => ((((k.val:ℤ)-n : ℤ) : ZMod (n+1)),decide (k.val ≤ n))
  have hg : Function.Injective g := by
    intro k k' hk
    simp only [g,Prod.mk.injEq] at hk
    obtain ⟨h1,h2⟩ := hk
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h3 : (k'.val:ℤ)-n-((k.val:ℤ)-n)=0 := by
      apply Int.eq_zero_of_abs_lt_dvd h1
      have := k.isLt; have := k'.isLt
      rw [abs_lt]
      by_cases hk : k.val ≤ n
      · have hk' : k'.val ≤ n := by simpa [hk] using h2.symm
        constructor <;> push_cast <;> omega
      · have hk' : ¬ k'.val ≤ n := by simpa [hk] using h2.symm
        constructor <;> push_cast <;> omega
    exact Fin.ext (by omega)
  have a : ∑ k : Fin (2*n+1),f (g k).1.valMinAbs ≤ 2*(2*(1+1/s)) := by
    have := sum_inj_le' g hg (fun p => f p.1.valMinAbs) (fun _ => (Real.exp_pos _).le)
    have hz := displacement_sum (fun k : ZMod (n+1) => k.valMinAbs) (fun _ _ h => ZMod.injective_valMinAbs h) hs
    rw [Fintype.sum_prod_type] at this
    simp only [Fintype.sum_bool] at this
    simp only [f] at this hz ⊢
    rw [sum_add_distrib] at this
    linarith
  have b := displacement_sum (fun k : ZMod M => k.valMinAbs) (fun _ _ h => ZMod.injective_valMinAbs h) hs
  have e : (∑ z : Off n M,Real.exp (-s*perLen z))=
      (∑ k : Fin (2*n+1),f (g k).1.valMinAbs)*((∑ j : ZMod M,f j.valMinAbs)*(∑ j : ZMod M,f j.valMinAbs)) := by
    simp only [Fintype.sum_prod_type,perLen,Nat.cast_add,mul_add,Real.exp_add,f,g]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [e]
  calc _ ≤ (2*(2*(1+1/s)))*((2*(1+1/s))*(2*(1+1/s))) :=
        mul_le_mul a (mul_le_mul b b (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- **The cost of a matrix with entries at most one that is exponentially local
in the torus metric.** -/
theorem offNorm_local_per (A : Matrix J J ℝ) {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0<μ)
    (h1 : ∀ b c,|A b c| ≤ 1) (hl : ∀ b c,|A b c| ≤ Real.exp a*Real.exp (-(μ*torusDist b c))) :
    offNorm A ≤ 8*(Real.exp 1*(2*(2*a/μ+2))^3+(2*(1+2/μ))^3) := by
  set R := 2*a/μ with hR
  have hR0 : 0 ≤ R := by positivity
  set s := 1/(R+1) with hsdef
  have hs : 0<s := by positivity
  set m : Off n M → ℝ := fun z => Real.exp 1*Real.exp (-s*perLen z)+Real.exp (-(μ/2)*perLen z)
  have hpt : ∀ σ σ' x z,offEntry A σ σ' x z ≤ m z := by
    intro σ σ' x z
    unfold offEntry
    split_ifs with h
    · set L := (perLen z:ℝ)
      have hL0 : 0 ≤ L := Nat.cast_nonneg _
      have e1 := Real.exp_pos (-s*L); have e2 := Real.exp_pos (-(μ/2)*L)
      have hdist := perLen_dist x z h σ σ'
      by_cases hc : L ≤ R
      · have : (1:ℝ) ≤ Real.exp 1*Real.exp (-s*L) := by
          rw [← Real.exp_add]; apply Real.one_le_exp
          have : s*L ≤ 1 := by
            rw [hsdef,one_div,inv_mul_le_iff₀ (by positivity)]; linarith
          linarith
        have := h1 (coordAt σ x) (coordAt σ' (offTarget x z h))
        simp only [m]; linarith
      · have hb := hl (coordAt σ x) (coordAt σ' (offTarget x z h))
        rw [hdist] at hb
        have : Real.exp a*Real.exp (-(μ*L)) ≤ Real.exp (-(μ/2)*L) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : R*μ=2*a := by rw [hR]; field_simp
          nlinarith
        have : 0 ≤ Real.exp 1*Real.exp (-s*L) := by positivity
        simp only [m]; linarith
    · simp only [m]; positivity
  have hsup : ∀ σ σ' z,(univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z) ≤ m z :=
    fun σ σ' z => sup'_le _ _ fun x _ => hpt σ σ' x z
  have hsum : ∑ z : Off n M,m z ≤ 2*(Real.exp 1*(2*(2*a/μ+2))^3+(2*(1+2/μ))^3) := by
    simp only [m,sum_add_distrib,← mul_sum]
    have a1 := perLen_sum (n:=n) (M:=M) hs
    have a2 := perLen_sum (n:=n) (M:=M) (show 0<μ/2 by positivity)
    have e1 : 1/s=R+1 := by rw [hsdef]; field_simp
    have e2 : 1/(μ/2)=2/μ := by field_simp
    rw [e1] at a1; rw [e2] at a2
    have : (2*(1+(R+1)))=2*(2*a/μ+2) := by rw [hR]; ring
    rw [this] at a1
    have := mul_le_mul_of_nonneg_left a1 (Real.exp_pos 1).le
    linarith
  unfold offNorm
  calc ∑ σ : Bool,∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty (fun x : I => offEntry A σ σ' x z)
      ≤ ∑ σ : Bool,∑ σ' : Bool,∑ z : Off n M,m z :=
        sum_le_sum fun σ _ => sum_le_sum fun σ' _ => sum_le_sum fun z _ => hsup σ σ' z
    _ = 4*∑ z : Off n M,m z := by simp [Fintype.sum_bool]; ring
    _ ≤ _ := by linarith

/-- **le:gr-cost for the bare periodic propagation**, in both time directions:
`‖e^{tJ}‖_off≤8[e(2(2|t|κ/μ+2))³+(2(1+2/μ))³]`, constants depending on `ν` only. -/
theorem gr_cost_periodic (hν : 0<ν) :
    ∃ κ μ : ℝ,0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] (t : ℝ),
      offNorm (perMat ν n M t) ≤ 8*(Real.exp 1*(2*(2*(abs t*κ)/μ+2))^3+(2*(1+2/μ))^3) := by
  obtain ⟨κ,μ,hκ,hμ,h⟩ := per_locality hν
  refine ⟨κ,μ,hκ,hμ,fun n M _ t => ?_⟩
  exact offNorm_local_per _ (by positivity) hμ (fun b c => perMat_le_one hν t b c) (fun b c => h n M t b c)

end

end SlabHeat3D
