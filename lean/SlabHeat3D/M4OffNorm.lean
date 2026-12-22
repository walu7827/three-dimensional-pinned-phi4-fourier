import SlabHeat3D.M4Locality
import SlabHeat3D.M4GrLayer
import SlabHeat3D.M4ReadOne

/-!
# M4: the offset norm and le:gr-cost for the slab propagation

growing.tex: "For a matrix `A` put `‖A‖_off=∑_z sup_x|A_{x,x+z}|`, with both
components, zero outside the slab and the shortest periodic representative. It
bounds the absolute row and column sums" (`offNorm_row`, `offNorm_col`).

le:gr-cost: "For `0≤t≤2H`, `‖U(t)‖_off≤C(1+H)^C`." Proof: "The entries are at most
one, and the exponential locality of the one-leg propagation gives
`|U(t)_{x,x+z}|≤Ce^{Ct-c|z|}`. Sum separately inside and outside distance
`C'(1+t)`." Here (`gr_cost_flow`): `‖U(τ)‖_off≤4[e(2(2κτ/μ+2))³+(2(1+2/μ))³]`.

An offset `z=(k,f)` has normal part `k-n` (`k<2n+1`) and transverse part `f`;
its length is `|k-n|+|f_1|+|f_2|` with the shortest periodic representatives.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- Offsets: normal displacement `k-n` and a transverse displacement. -/
abbrev Off (n M : ℕ) := Fin (2*n+1) × Face M

/-- The component `σ` (`false`: position, `true`: momentum) at a site. -/
def coordAt (σ : Bool) (x : I) : J := if σ then Sum.inr x else Sum.inl x

/-- The length `|z|` of an offset. -/
def offLen (z : Off n M) : ℕ :=
  (((z.1.val:ℤ)-n)).natAbs+z.2.1.valMinAbs.natAbs+z.2.2.valMinAbs.natAbs

/-- The site `x+z`, when it lies in the slab. -/
def offTarget (x : I) (z : Off n M) (h : 0 ≤ (x.1.val:ℤ)+z.1.val-n ∧ (x.1.val:ℤ)+z.1.val-n ≤ n) : I :=
  (⟨((x.1.val:ℤ)+z.1.val-n).toNat,by omega⟩,x.2+z.2)

/-- `|A_{x,x+z}|` between components `σ,σ'`, zero outside the slab. -/
def offEntry (A : Matrix J J ℝ) (σ σ' : Bool) (x : I) (z : Off n M) : ℝ :=
  if h : 0 ≤ (x.1.val:ℤ)+z.1.val-n ∧ (x.1.val:ℤ)+z.1.val-n ≤ n then
    |A (coordAt σ x) (coordAt σ' (offTarget x z h))|
  else 0

/-- **The offset norm** `‖A‖_off=∑_{σ,σ'}∑_z sup_x|A_{(σ,x),(σ',x+z)}|`. -/
def offNorm (A : Matrix J J ℝ) : ℝ :=
  ∑ σ : Bool,∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z

omit [NeZero M] in
theorem offEntry_nonneg (A : Matrix J J ℝ) (σ σ' : Bool) (x : I) (z : Off n M) : 0 ≤ offEntry A σ σ' x z := by
  unfold offEntry; split_ifs <;> positivity

/-- The offset from `x` to `y`. -/
def offOf (x y : I) : Off n M := (⟨y.1.val+n-x.1.val,by omega⟩,y.2-x.2)

omit [NeZero M] in
theorem offEntry_offOf (A : Matrix J J ℝ) (σ σ' : Bool) (x y : I) :
    offEntry A σ σ' x (offOf x y)=|A (coordAt σ x) (coordAt σ' y)| := by
  unfold offEntry offOf
  have h1 : (x.1.val:ℤ)+((y.1.val+n-x.1.val:ℕ):ℤ)-n=y.1.val := by
    have : x.1.val ≤ n := Nat.lt_succ_iff.mp x.1.isLt
    push_cast [Nat.sub_add_comm, show x.1.val ≤ y.1.val+n by omega]; ring
  rw [dif_pos (by simp only [Fin.val_mk]; rw [h1]; omega)]
  congr 3
  unfold offTarget
  apply Prod.ext
  · apply Fin.ext; simp only [Fin.val_mk]; rw [h1]; simp
  · simp

omit [NeZero M] in
theorem offOf_inj_right (x : I) : Function.Injective (offOf (n:=n) (M:=M) x) := by
  intro y y' h
  simp only [offOf,Prod.mk.injEq,Fin.mk.injEq] at h
  apply Prod.ext
  · apply Fin.ext; have := x.1.isLt; omega
  · exact sub_left_inj.mp h.2

omit [NeZero M] in
theorem offOf_inj_left (y : I) : Function.Injective fun x : I => offOf (n:=n) (M:=M) x y := by
  intro x x' h
  simp only [offOf,Prod.mk.injEq,Fin.mk.injEq] at h
  have hx := x.1.isLt; have hx' := x'.1.isLt
  apply Prod.ext
  · apply Fin.ext; omega
  · exact sub_right_inj.mp h.2

theorem sum_inj_le' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (hg : Function.Injective g) (F : β → ℝ) (hF : ∀ b,0 ≤ F b) : ∑ a,F (g a) ≤ ∑ b,F b := by
  rw [← Finset.sum_image (f:=F) (fun a _ b _ h => hg h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hF b

theorem coord_sum (f : J → ℝ) : ∑ b,f b=∑ σ' : Bool,∑ y : I,f (coordAt σ' y) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [coordAt,if_true,Bool.false_eq_true,if_false]
  ring

theorem coord_cases (a : J) : ∃ σ x,a=coordAt (n:=n) (M:=M) σ x := by
  cases a with
  | inl x => exact ⟨false,x,rfl⟩
  | inr x => exact ⟨true,x,rfl⟩

/-- **`‖A‖_off` bounds the absolute row sums.** -/
theorem offNorm_row (A : Matrix J J ℝ) (a : J) : ∑ b,|A a b| ≤ offNorm A := by
  obtain ⟨σ,x,rfl⟩ := coord_cases a
  rw [coord_sum]
  have hnn : ∀ σ σ' z,0 ≤ univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z :=
    fun σ σ' z => (offEntry_nonneg A σ σ' x z).trans (le_sup' (fun x : I => offEntry A σ σ' x z) (mem_univ x))
  calc ∑ σ' : Bool,∑ y : I,|A (coordAt σ x) (coordAt σ' y)|
      ≤ ∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z := by
        refine sum_le_sum fun σ' _ => ?_
        calc ∑ y : I,|A (coordAt σ x) (coordAt σ' y)|=∑ y : I,offEntry A σ σ' x (offOf x y) := by
              simp only [offEntry_offOf]
          _ ≤ ∑ z : Off n M,offEntry A σ σ' x z :=
              sum_inj_le' _ (offOf_inj_right x) _ (offEntry_nonneg A σ σ' x)
          _ ≤ _ := sum_le_sum fun z _ => le_sup' (fun x : I => offEntry A σ σ' x z) (mem_univ x)
    _ ≤ offNorm A := by
        unfold offNorm
        exact single_le_sum (f:=fun σ => ∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty
          fun x : I => offEntry A σ σ' x z) (fun σ _ => sum_nonneg fun σ' _ => sum_nonneg fun z _ => hnn σ σ' z)
          (mem_univ σ)

/-- **`‖A‖_off` bounds the absolute column sums.** -/
theorem offNorm_col (A : Matrix J J ℝ) (b : J) : ∑ a,|A a b| ≤ offNorm A := by
  obtain ⟨σ',y,rfl⟩ := coord_cases b
  rw [coord_sum (fun a => |A a (coordAt σ' y)|)]
  have hnn : ∀ σ σ' z,0 ≤ univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z :=
    fun σ σ' z => (offEntry_nonneg A σ σ' y z).trans (le_sup' (fun x : I => offEntry A σ σ' x z) (mem_univ y))
  unfold offNorm
  refine sum_le_sum fun σ _ => ?_
  calc ∑ x : I,|A (coordAt σ x) (coordAt σ' y)|
      ≤ ∑ x : I,univ.sup' univ_nonempty fun x' : I => offEntry A σ σ' x' (offOf x y) := by
        refine sum_le_sum fun x _ => ?_
        rw [← offEntry_offOf]
        exact le_sup' (fun x' : I => offEntry A σ σ' x' (offOf x y)) (mem_univ x)
    _ ≤ ∑ z : Off n M,univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z :=
        sum_inj_le' (fun x : I => offOf x y) (offOf_inj_left y) _ (hnn σ σ')
    _ ≤ ∑ σ' : Bool,∑ z : Off n M,univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z :=
        single_le_sum (f:=fun σ' => ∑ z : Off n M,univ.sup' univ_nonempty fun x : I => offEntry A σ σ' x z)
          (fun σ' _ => sum_nonneg fun z _ => hnn σ σ' z) (mem_univ σ')

/-! ### The cost of an exponentially local matrix with bounded entries -/

omit [NeZero M] in
theorem offLen_dist (x : I) (z : Off n M) (h : 0 ≤ (x.1.val:ℤ)+z.1.val-n ∧ (x.1.val:ℤ)+z.1.val-n ≤ n)
    (σ σ' : Bool) :
    coordDist (coordAt σ x) (coordAt σ' (offTarget x z h))=offLen z := by
  have hs : ∀ τ (w : I),coordSite (coordAt (n:=n) (M:=M) τ w)=w := by
    intro τ w; cases τ <;> rfl
  unfold coordDist
  rw [hs,hs]
  unfold slabDistance slabSteps offLen offTarget
  congr 1
  simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left]
  congr 2
  omega

theorem offLen_sum {s : ℝ} (hs : 0<s) :
    ∑ z : Off n M,Real.exp (-s*offLen z) ≤ (2*(1+1/s))^3 := by
  let x := fun k : Fin (2*n+1) => (k.val:ℤ)-n
  let y := fun j : ZMod M => j.valMinAbs
  have a := displacement_sum x (fun j k h => Fin.ext (by unfold x at h; omega)) hs
  have b := displacement_sum y (fun _ _ h => ZMod.injective_valMinAbs h) hs
  let f := fun m : ℤ => Real.exp (-s*m.natAbs)
  have e : (∑ z : Off n M,Real.exp (-s*offLen z))=
      (∑ k,f (x k))*((∑ j,f (y j))*(∑ j,f (y j))) := by
    simp only [Fintype.sum_prod_type,offLen,Nat.cast_add,mul_add,Real.exp_add,x,y,f]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring
  rw [e]
  calc (∑ k,f (x k))*((∑ j,f (y j))*(∑ j,f (y j)))
      ≤ (2*(1+1/s))*((2*(1+1/s))*(2*(1+1/s))) :=
        mul_le_mul a (mul_le_mul b b (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- **The cost of an exponentially local matrix with entries at most one**:
`|A_{bc}|≤min(1,e^{a-μ·dist})` gives `‖A‖_off≤4[e(2(2a/μ+2))³+(2(1+2/μ))³]`. -/
theorem offNorm_local (A : Matrix J J ℝ) {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0<μ)
    (h1 : ∀ b c,|A b c| ≤ 1) (hl : ∀ b c,|A b c| ≤ Real.exp a*Real.exp (-(μ*coordDist b c))) :
    offNorm A ≤ 4*(Real.exp 1*(2*(2*a/μ+2))^3+(2*(1+2/μ))^3) := by
  set R := 2*a/μ with hR
  have hR0 : 0 ≤ R := by positivity
  set s := 1/(R+1) with hsdef
  have hs : 0<s := by positivity
  set m : Off n M → ℝ := fun z => Real.exp 1*Real.exp (-s*offLen z)+Real.exp (-(μ/2)*offLen z)
  have hpt : ∀ σ σ' x z,offEntry A σ σ' x z ≤ m z := by
    intro σ σ' x z
    unfold offEntry
    split_ifs with h
    · set L := (offLen z:ℝ)
      have hL0 : 0 ≤ L := Nat.cast_nonneg _
      have e1 := Real.exp_pos (-s*L); have e2 := Real.exp_pos (-(μ/2)*L)
      have hdist := offLen_dist x z h σ σ'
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
  have hsum : ∑ z : Off n M,m z ≤ Real.exp 1*(2*(2*a/μ+2))^3+(2*(1+2/μ))^3 := by
    simp only [m,sum_add_distrib,← mul_sum]
    have a1 := offLen_sum (n:=n) (M:=M) hs
    have a2 := offLen_sum (n:=n) (M:=M) (show 0<μ/2 by positivity)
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

/-! ### le:gr-cost for the one-leg propagation -/

/-- The matrix of `U(τ)=e^{τC^T}`. -/
def oneLegMat (U : Matrix I I ℝ) (τ : ℝ) : Matrix J J ℝ :=
  fun b c => (oneCoefficientFlow U τ (Pi.single c 1)) b

theorem faceGamma_diag : (faceGamma (n:=n) (M:=M))=diagonal (Sum.elim 0 (friction (n:=n) (M:=M))) := by
  rw [faceGamma,← fromBlocks_diagonal]
  congr 1
  exact diagonal_zero.symm

/-- **The entries of `U(τ)` are at most one** (contraction). -/
theorem oneLegMat_le_one {U : Matrix I I ℝ} (hu : Uᵀ=U) {τ : ℝ} (hτ : 0 ≤ τ) (b c : J) :
    |oneLegMat U τ b c| ≤ 1 := by
  have hγ : ∀ x,0 ≤ Sum.elim (0 : I → ℝ) (friction (n:=n) (M:=M)) x := by
    intro x; cases x
    · simp
    · exact (friction_le_two _).1
  have h := FiniteMin.mflow_contract ((energyDriftMatrix U)ᵀ) (Sum.elim (0 : I → ℝ) (friction (n:=n) (M:=M)))
    (by rw [transpose_transpose,drift_add_transpose hu,faceGamma_diag]; ext i j; simp [smul_apply])
    hγ hτ (Pi.single c 1)
  have e : FiniteMin.mflow (energyDriftMatrix U)ᵀ τ=oneCoefficientFlow U τ := rfl
  rw [e] at h
  set v := oneCoefficientFlow U τ (Pi.single c 1)
  have h1 : (Pi.single c (1:ℝ)) ⬝ᵥ (Pi.single c 1)=1 := by
    rw [dotProduct_single,Pi.single_eq_same,mul_one]
  have h2 : v b^2 ≤ v ⬝ᵥ v := by
    unfold dotProduct
    rw [sq]
    exact single_le_sum (f:=fun x => v x*v x) (fun x _ => mul_self_nonneg _) (mem_univ b)
  have : v b^2 ≤ 1 := by linarith
  show |v b| ≤ 1
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

omit [NeZero M] in
/-- **le:gr-cost** for the slab propagation: `‖U(τ)‖_off≤C(1+τ)^3`, with
constants depending on `ν` only. -/
theorem gr_cost_flow {ν : ℝ} (hν : 0<ν) :
    ∃ κ μ : ℝ,0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {τ : ℝ},0 ≤ τ →
      offNorm (oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) τ) ≤
        4*(Real.exp 1*(2*(2*(τ*κ)/μ+2))^3+(2*(1+2/μ))^3) := by
  obtain ⟨κ,μ,hκ,hμ,h⟩ := flow_locality hν
  refine ⟨κ,μ,hκ,hμ,fun n M _ ε hε hs τ hτ => ?_⟩
  have hu : (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ=hartreeEnergyRoot n M hν zero_le_one hε hs := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (physical_energy_root_posDef (n:=n) (M:=M) hν zero_le_one hε hs).isHermitian.eq
  exact offNorm_local _ (by positivity) hμ (fun b c => oneLegMat_le_one hu hτ b c)
    (fun b c => h n M hε hs hτ b c)

end

end SlabHeat3D
