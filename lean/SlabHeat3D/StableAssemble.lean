import SlabHeat3D.StableBounds
import SlabHeat3D.StableChain
import SlabHeat3D.SlabReturnTail

/-! # M3, the proof of (stable): the energy chain in exact coordinates

Paper (technical.tex): "Suppose that `K_e^*` has unit vectors `u` with
`K_e^*u=o(1)`. … `n(-K_0+B_0^*B_0)u+nε²M_Gd=o(1)`. … The real part gives
`√n‖B_0u‖=O(1)`, and the equation implies `‖K_0u‖=o(1)`. … Apply these
bounds to the equation for `u` to obtain `‖Eu‖=o(1)`."

The unit vector `u` of `quadSpace` is `Φy` with `y` sector symmetric; the
normalized coefficient `ŷ=y/‖y‖` has `‖y‖≥1/‖Φ‖`, so `K_e^*Φŷ=O(K_e^*u)`
(`exact_unit`). With `K=-K_0`, `B=B_0` (on symmetric coefficients
`B_0^*B_0=2·faceProj`, `bStab_adjoint`) and `S=-K_0^{-1}E`, the equation
of `stable_equation` is the equation of `stable_chain` (`exact_chain_eq`).
`S` commutes with the transposition (`stable_window_sym`), so
`‖B_0S‖≤√2‖bMap∘S‖`.
-/

namespace SlabHeat3D.EulerSum
open Filter Topology Matrix Finset MeasureTheory Real
open scoped InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The window with the transposition -/

/-- **`S=K_0^{-1}E` for the exact stiffness, with the transposition**: the
data of `stable_window_exact`, the symmetries `φ(-k)=φ k`, `θ(-k)=θ k`, and
`T S=S T` for the transposition `T` (`commute_of_inverse`). -/
theorem stable_window_sym : ∃ ε0,0<ε0 ∧ ∃ A0 c A : ℝ,0<c ∧ ∀ (M : ℕ) [NeZero M] {ε : ℝ},0<ε → ε ≤ ε0 →
    ∀ n : ℕ,A0 ≤ ε*((n+1:ℕ):ℝ) →
    ∃ φ : Face M → Fin (n+1) → Fin (n+1) → ℝ,∃ θ : Face M → Fin (n+1) → ℝ,
      (∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) ∧ (∀ k j,θ k j ∈ Set.Icc 0 π) ∧
      (∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
        Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j) ∧
      (∀ k,φ (-k)=φ k) ∧ (∀ k,θ (-k)=θ k) ∧
      ∀ θs,0<θs → ∃ S : QSpace n M →L[ℝ] QSpace n M,
        S.comp (kMap (energyRoot n M ε))=eMap φ θ θs ∧ S.comp (eMap φ θ θs)=S ∧
        ContinuousLinearMap.adjoint S=-S ∧ ‖S‖ ≤ π*((n+1:ℕ):ℝ)/(c*θs) ∧
        ‖bMap.comp S‖ ≤ 2*abs A*π*Real.sqrt ((n+1:ℕ):ℝ)/(c*θs) ∧ tMap.comp S=S.comp tMap := by
  obtain ⟨ε0,ε00,A0,c,A,c0,hd⟩ := gap_face_data
  refine ⟨ε0,ε00,A0,c,A,c0,fun M _ ε hε hε0 n hA => ?_⟩
  obtain ⟨φ,θ,h,hθ,eigH,eig,gapc,up,upπ,amp,hφ,hθn⟩ := hd M hε hε0 n hA
  refine ⟨φ,θ,h,hθ,eigH,hφ,hθn,fun θs hθs => ?_⟩
  obtain ⟨S,hSK,hSE,hS,hn,hb⟩ := stable_window h hφ (energyRoot_symm ε) eig hθn c0 hθs
    (fun α => Real.sqrt_nonneg _) gapc up upπ amp
  refine ⟨S,hSK,hSE,hS,hn,hb,commute_of_inverse hSK hSE ?_ ?_ (kMap_transpose _) (eMap_transpose hφ hθn θs)
    tMap_tMap⟩
  · ext1 v; refine toMat_inj ?_
    show winE φ θ θs (winE φ θ θs (toMat v))=winE φ θ θs (toMat v)
    exact winE_idem h hφ hθn θs _
  · ext1 v; refine toMat_inj ?_
    show liouv (energyRoot n M ε) (winE φ θ θs (toMat v))=winE φ θ θs (liouv (energyRoot n M ε) (toMat v))
    exact liouv_winE h hφ (energyRoot_symm ε) eig hθn θs _

/-! ### `B_0` is bounded -/

section bnd
variable {n M : ℕ} [NeZero M]

theorem faceSq_le (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    faceSq Y ≤ 2*∑ r,∑ i,Y r i^2 := by
  have one (g : Face M → Site n M) (hg : Function.Injective g) :
      (∑ a,∑ i,Y (Sum.inr (g a)) i^2) ≤ ∑ r,∑ i,Y r i^2 := by
    have hi : Function.Injective (fun a => (Sum.inr (g a) : SlabCoord (Site n M))) :=
      fun a b h => hg (Sum.inr_injective h)
    rw [← sum_image (f:=fun r => ∑ i,Y r i^2) (fun a _ b _ h => hi h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => sum_nonneg fun i _ => sq_nonneg _
  have l := one (left (n:=n)) fun a b h => (Prod.ext_iff.mp h).2
  have r := one (right (n:=n)) fun a b h => (Prod.ext_iff.mp h).2
  unfold faceSq
  simp only [sum_add_distrib]
  linarith

theorem bMap_le (v : QSpace n M) : ‖bMap v‖ ≤ Real.sqrt 2*‖v‖ := by
  have h : ‖bMap v‖^2 ≤ (Real.sqrt 2*‖v‖)^2 := by
    rw [bMap_norm,mul_pow,Real.sq_sqrt zero_le_two,eu_norm_mat,hsN_sq]
    exact faceSq_le _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem bStab_norm : ‖(bStab : QSpace n M →L[ℝ] _)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
  have e : bStab v=Real.sqrt 2 • bMap (symMap v) := rfl
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have s : ‖symMap v‖ ≤ ‖v‖ := by
    calc ‖symMap v‖ ≤ ‖(symMap : QSpace n M →L[ℝ] QSpace n M)‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1*‖v‖ := mul_le_mul_of_nonneg_right symMap_norm (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  calc Real.sqrt 2*‖bMap (symMap v)‖ ≤ Real.sqrt 2*(Real.sqrt 2*‖symMap v‖) :=
        mul_le_mul_of_nonneg_left (bMap_le _) (Real.sqrt_nonneg _)
    _ = 2*‖symMap v‖ := by rw [← mul_assoc,Real.mul_self_sqrt zero_le_two]
    _ ≤ 2*‖v‖ := mul_le_mul_of_nonneg_left s zero_le_two

end bnd

/-! ### `Ψ=O₂D_n` is bounded -/

/-- **`‖O₂D_n‖` is bounded uniformly** for `n≤AM` and small `ε`
(Lemma le:return-tail on `[0,n]`, `slab_return_bound`, with the output
`D_nY` itself as test coefficient). -/
theorem psiMap_bound {A : ℝ} (hA : 0 ≤ A) : ∃ ε1>0,∃ Q : ℝ,∀ (n M : ℕ) [NeZero M],(n:ℝ) ≤ A*M →
    ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4),ε ≤ ε1 → ‖psiMap (n:=n) (M:=M) hε hs‖ ≤ Q := by
  obtain ⟨E,Cr,E0,-,Cr0,hr⟩ := slab_return_bound one_pos hA
  set K := Real.exp (2*gradeExponent 1 1*((2:ℕ)+1:ℝ)^4)
  have K0 : 0<K := Real.exp_pos _
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  refine ⟨min E (min (1/(2*n3W 1 1+1)) (1/(10*K))),lt_min E0 (lt_min (by positivity) (by positivity)),
    Real.sqrt 3*Cr*(1+2*stiffW 1 1),fun n M _ hnM ε hε hs hε1 => ?_⟩
  have hεE : ε ≤ E := hε1.trans (min_le_left _ _)
  have hsm : ε*n3W 1 1 ≤ 1/2 := by
    have : ε ≤ 1/(2*n3W 1 1+1) := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ε*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small : ε*K ≤ 1/10 := by
    have : ε ≤ 1/(10*K) := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ε*K ≤ 1/(10*K)*K := mul_le_mul_of_nonneg_right this K0.le
      _ = 1/10 := by field_simp
  set Ah := energyRoot n M ε*(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹
  have hA2 : ‖Ah‖^2 ≤ 2*stiffW 1 1 := by
    have h1 : ‖Ah‖ ≤ ‖energyRoot n M ε‖ := by
      calc ‖Ah‖ ≤ ‖energyRoot n M ε‖*‖(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹‖ := l2_opNorm_mul _ _
        _ ≤ ‖energyRoot n M ε‖*1 := mul_le_mul_of_nonneg_left (hartree_inv_norm hε hs) (norm_nonneg _)
        _ = _ := mul_one _
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) (root_norm_sq hε hsm)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set Y := toHartree hε hs (toMat v)
  set D := physicalFourthReturn one_pos zero_le_one hε hs Y
  have hDs : ∀ a b,D a b=D b a := physical_fourth_return_symmetric one_pos zero_le_one hε hs Y
  have hD : Dᵀ=D := by ext a b; exact hDs b a
  -- `‖Ψv‖²≤3‖D‖²`
  have g := o2_gram (n:=n) (M:=M) one_pos zero_le_one hε hs (Cexp:=2*gradeExponent 1 1) le_rfl small hD hD
  have e : ‖psiMap (n:=n) (M:=M) hε hs v‖^2=∫ x,physicalO2 one_pos zero_le_one hε hs D x*
      physicalO2 one_pos zero_le_one hε hs D x ∂gibbs n M 1 1 ε := by
    rw [← real_inner_self_eq_norm_sq]
    exact real_trial_inner one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs D)
      (physicalO2_temperate one_pos zero_le_one hε hs D)
  have q0 : 0 ≤ quadraticCoeffSq D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq : Real.sqrt (quadraticCoeffSq D)*Real.sqrt (quadraticCoeffSq D)=quadraticCoeffSq D :=
    Real.mul_self_sqrt q0
  have e2 : (∑ a,∑ b,D a b*D a b)=quadraticCoeffSq D := by simp only [quadraticCoeffSq,sq]
  rw [mul_assoc,hq,e2] at g
  have g' : ‖psiMap (n:=n) (M:=M) hε hs v‖^2 ≤ 3*quadraticCoeffSq D := by
    rw [e]; have := (abs_le.mp g).2; nlinarith
  -- `‖D‖≤C‖Y‖`
  have r := hr n M hnM ε hε hεE hs D Y hDs
  have pr : quadraticTensorPair D (physicalFourthReturn one_pos (by norm_num : (0:ℝ) ≤ 1) hε hs Y)=
      2*quadraticCoeffSq D := by
    show (Nat.factorial 2 : ℝ)*∑ a,∑ b,D a b*D a b=_
    rw [e2]; norm_num
  rw [pr] at r
  set sD := Real.sqrt (quadraticCoeffSq D)
  set sY := Real.sqrt (quadraticCoeffSq Y)
  have sD0 : 0 ≤ sD := Real.sqrt_nonneg _
  have sY0 : 0 ≤ sY := Real.sqrt_nonneg _
  have tn : quadraticTensorNorm D*quadraticTensorNorm Y=2*(sD*sY) := by
    simp only [quadraticTensorNorm,Real.sqrt_mul (Nat.cast_nonneg _),sD,sY]
    have : Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)*Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)=2 := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_num
    calc _ = (Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)*Real.sqrt ((Nat.factorial 2 : ℕ):ℝ))*
        (Real.sqrt (quadraticCoeffSq D)*Real.sqrt (quadraticCoeffSq Y)) := by ring
      _ = _ := by rw [this]
  rw [tn,abs_of_nonneg (by positivity)] at r
  have hsD : sD ≤ Cr*sY := by
    rcases sD0.lt_or_eq with h | h
    · have : sD*sD ≤ sD*(Cr*sY) := by rw [hq]; nlinarith
      exact le_of_mul_le_mul_left this h
    · rw [← h]; positivity
  -- `‖Y‖≤(1+‖A‖²)‖v‖`
  have hc := chart_frob Ah (toMat v)
  rw [qcs_norm] at hc
  have hY : sY ≤ (1+2*stiffW 1 1)*‖v‖ := by
    have : quadraticCoeffSq Y ≤ ((1+2*stiffW 1 1)*‖v‖)^2 := by
      refine hc.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,this⟩
  have fin : ‖psiMap (n:=n) (M:=M) hε hs v‖^2 ≤ (Real.sqrt 3*Cr*(1+2*stiffW 1 1)*‖v‖)^2 := by
    have h3 : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
    have : quadraticCoeffSq D ≤ (Cr*((1+2*stiffW 1 1)*‖v‖))^2 := by
      rw [← hq,← sq]
      exact pow_le_pow_left₀ sD0 (hsD.trans (mul_le_mul_of_nonneg_left hY Cr0.le)) 2
    calc _ ≤ 3*quadraticCoeffSq D := g'
      _ ≤ 3*(Cr*((1+2*stiffW 1 1)*‖v‖))^2 := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by
        rw [show (Real.sqrt 3*Cr*(1+2*stiffW 1 1)*‖v‖)^2=Real.sqrt 3^2*(Cr*((1+2*stiffW 1 1)*‖v‖))^2 by ring,h3]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp fin

/-! ### The equation in the form of `stable_chain` -/

section unit
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

instance quadSpace_complete : CompleteSpace (quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :=
  FiniteDimensional.complete ℝ _

/-- A matrix as a coefficient vector. -/
def ofMat (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : QSpace n M :=
  (EuclideanSpace.equiv _ ℝ).symm fun p => Y p.1 p.2

theorem toMat_ofMat (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : toMat (ofMat Y)=Y := rfl

/-- **The equation in the form `-Ku+B^*Bu+ε²d=z`** with `K=-K_0`, `B=B_0`. -/
theorem exact_chain_eq (hn : 0<n) {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) :
    -(-kMap (energyRoot n M ε)) y+ContinuousLinearMap.adjoint bStab (bStab y)+
        ε^2 • dVec (n:=n) (M:=M) hε hs y=
      zVec (n:=n) (M:=M) hε hs ((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
        ⟨phiMap (n:=n) (M:=M) hε hs y,phiMap_mem hε hs hy⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
          Lp ℝ 2 (gibbs n M 1 1 ε)) := by
  have h1 : (toMat y)ᵀ=toMat y := hy.1
  have e1 : -(-kMap (energyRoot n M ε)) y+ContinuousLinearMap.adjoint bStab (bStab y)+
      ε^2 • dVec (n:=n) (M:=M) hε hs y=kMap (energyRoot n M ε) y+(2:ℝ) • faceMap y+
      ε^2 • dVec (n:=n) (M:=M) hε hs y := by
    rw [bStab_adjoint h1,ContinuousLinearMap.neg_apply,neg_neg]
  exact e1.trans (stable_equation (n:=n) (M:=M) hε hs hn hy)

theorem dVec_smul (c : ℝ) (y : QSpace n M) :
    dVec (n:=n) (M:=M) hε hs (c • y)=c • dVec (n:=n) (M:=M) hε hs y := by
  simp only [dVec,map_smul]; rw [smul_comm]

/-- **The normalized coefficient** of a unit vector `u=Φy₀` of `quadSpace`:
`ŷ=y₀/‖y₀‖∈V_s` is a unit vector with `-Kŷ+B^*Bŷ+ε²d(ŷ)=z`,
`‖z‖≤‖Φ‖²‖K_e^*u‖/(2n)`. -/
theorem exact_unit_of (hn : 0<n) (u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) (hu : ‖u‖=1)
    (y₀ : QSpace n M) (hy₀ : y₀ ∈ secSub (n:=n) (M:=M))
    (hΦ : phiMap (n:=n) (M:=M) hε hs y₀=(u : Lp ℝ 2 (gibbs n M 1 1 ε))) :
    ∃ y : QSpace n M,y ∈ secSub (n:=n) (M:=M) ∧ ‖y‖=1 ∧ ∃ z : QSpace n M,
      -(-kMap (energyRoot n M ε)) y+ContinuousLinearMap.adjoint bStab (bStab y)+
        ε^2 • dVec (n:=n) (M:=M) hε hs y=z ∧
      ‖z‖ ≤ (1/(2*n))*(‖phiMap (n:=n) (M:=M) hε hs‖^2*‖ContinuousLinearMap.adjoint
          (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) u‖) := by
  have hpos : 1 ≤ ‖phiMap (n:=n) (M:=M) hε hs‖*‖y₀‖ := by
    have := (phiMap (n:=n) (M:=M) hε hs).le_opNorm y₀
    rw [hΦ] at this
    have e : ‖(u : Lp ℝ 2 (gibbs n M 1 1 ε))‖=1 := hu
    linarith
  have y0 : 0<‖y₀‖ := by
    rcases (norm_nonneg y₀).lt_or_eq with h | h
    · exact h
    · rw [← h,mul_zero] at hpos; linarith
  have c0 : 0<‖y₀‖⁻¹ := inv_pos.mpr y0
  have e3 : ‖y₀‖⁻¹ ≤ ‖phiMap (n:=n) (M:=M) hε hs‖ := by
    rw [inv_le_iff_one_le_mul₀ y0]; exact hpos
  have eq0 := exact_chain_eq hε hs hn hy₀
  have e : (⟨phiMap (n:=n) (M:=M) hε hs y₀,phiMap_mem hε hs hy₀⟩ :
      quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)=u := Subtype.ext hΦ
  have eq1 : -(-kMap (energyRoot n M ε)) y₀+ContinuousLinearMap.adjoint bStab (bStab y₀)+
      ε^2 • dVec (n:=n) (M:=M) hε hs y₀=zVec (n:=n) (M:=M) hε hs
        ((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) u :
          quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) : Lp ℝ 2 (gibbs n M 1 1 ε)) :=
    eq0.trans (congrArg (fun w => zVec (n:=n) (M:=M) hε hs
      ((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) w :
        quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) : Lp ℝ 2 (gibbs n M 1 1 ε))) e)
  refine ⟨‖y₀‖⁻¹ • y₀,(secSub (n:=n) (M:=M)).smul_mem _ hy₀,?_,‖y₀‖⁻¹ • zVec (n:=n) (M:=M) hε hs
    ((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) u :
      quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) : Lp ℝ 2 (gibbs n M 1 1 ε)),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos c0,inv_mul_cancel₀ y0.ne']
  · rw [← eq1,dVec_smul,map_smul,map_smul,map_smul,smul_add,smul_add,smul_comm (‖y₀‖⁻¹) (ε^2),smul_neg]
  · have key : ∀ (w : QSpace n M) (a P : ℝ),0 ≤ P → ‖y₀‖⁻¹ ≤ P → ‖w‖ ≤ (1/(2*n))*(P*a) →
        ‖‖y₀‖⁻¹ • w‖ ≤ (1/(2*n))*(P^2*a) := by
      intro w a P P0 hP hw
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos c0]
      calc ‖y₀‖⁻¹*‖w‖ ≤ P*((1/(2*n))*(P*a)) := mul_le_mul hP hw (norm_nonneg _) P0
        _ = _ := by ring
    exact key _ _ _ (norm_nonneg _) e3 (zVec_norm (n:=n) (M:=M) hε hs _)

/-- **The normalized coefficient** of a unit vector `u` of `quadSpace`. -/
theorem exact_unit (hn : 0<n) (u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) (hu : ‖u‖=1) :
    ∃ y : QSpace n M,y ∈ secSub (n:=n) (M:=M) ∧ ‖y‖=1 ∧ ∃ z : QSpace n M,
      -(-kMap (energyRoot n M ε)) y+ContinuousLinearMap.adjoint bStab (bStab y)+
        ε^2 • dVec (n:=n) (M:=M) hε hs y=z ∧
      ‖z‖ ≤ (1/(2*n))*(‖phiMap (n:=n) (M:=M) hε hs‖^2*‖ContinuousLinearMap.adjoint
          (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs) u‖) := by
  have h := quadSpace_exact (n:=n) (M:=M) hε hs u
  obtain ⟨Y,hYs⟩ := h
  have hY := hYs.1
  have hYu := hYs.2
  refine exact_unit_of hε hs hn u hu (ofMat (n:=n) (M:=M) Y) hY ?_
  rw [phiMap_apply]; exact hYu

theorem kMap_neg_skew (v : QSpace n M) : ⟪v,(-kMap (energyRoot n M ε)) v⟫_ℝ=0 := by
  rw [ContinuousLinearMap.neg_apply,inner_neg_right,eu_inner_mat]
  show -frob (toMat v) (liouv (energyRoot n M ε) (toMat v))=0
  rw [liouv_skew (energyRoot_symm ε),neg_zero]

end unit

/-! ### Along the sequence -/

section seq
variable {n M : ℕ → ℕ} [∀ k,NeZero (M k)] {ε : ℕ → ℝ} (hε : ∀ k,0 ≤ ε k) (hs : ∀ k,3*ε k<(1:ℝ)^4)

/-- **"The real part gives `√n‖B_0u‖=O(1)`, and the equation implies
`‖K_0u‖=o(1)`."** Here only `‖B_0ŷ‖→0` and `‖K_0ŷ‖→0` are kept. -/
theorem exact_pre (hn : Tendsto (fun k => (n k:ℝ)) atTop atTop) {ℓ : ℝ}
    (nε : Tendsto (fun k => (n k:ℝ)*ε k^2) atTop (𝓝 ℓ))
    (y z : ∀ k,QSpace (n k) (M k)) (hy : ∀ k,‖y k‖=1)
    (eq : ∀ k,-(-kMap (energyRoot (n k) (M k) (ε k))) (y k)+ContinuousLinearMap.adjoint bStab (bStab (y k))+
        ε k^2 • dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)=z k)
    (hz : Tendsto (fun k => (n k:ℝ)*‖z k‖) atTop (𝓝 0)) {D : ℝ}
    (dbd : ∀ k,‖dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)‖ ≤ D) :
    Tendsto (fun k => ‖bStab (y k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖kMap (energyRoot (n k) (M k) (ε k)) (y k)‖) atTop (𝓝 0) := by
  have inv : Tendsto (fun k => ((n k:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have ev : ∀ᶠ k in atTop,(0:ℝ)<n k := hn.eventually (eventually_gt_atTop 0)
  have tz : Tendsto (fun k => ‖z k‖) atTop (𝓝 0) := by
    have := hz.mul inv
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [ev] with k hk
    field_simp
  have te : Tendsto (fun k => ε k^2) atTop (𝓝 0) := by
    have := nε.mul inv
    rw [mul_zero] at this
    · refine this.congr' ?_
      filter_upwards [ev] with k hk
      field_simp
  have tB2 : Tendsto (fun k => ‖bStab (y k)‖^2) atTop (𝓝 0) := by
    have lim : Tendsto (fun k => ‖z k‖+ε k^2*D) atTop (𝓝 0) := by
      simpa using tz.add (te.mul_const D)
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) lim
    rw [stable_energy (fun v => kMap_neg_skew (n:=n k) (M:=M k) (ε:=ε k) v) bStab (eq k)]
    calc ⟪y k,z k-ε k^2 • dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)⟫_ℝ
        ≤ ‖y k‖*‖z k-ε k^2 • dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)‖ := real_inner_le_norm _ _
      _ ≤ 1*(‖z k‖+ε k^2*D) := by
        rw [hy k]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) zero_le_one
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dbd k) (sq_nonneg _))
      _ = _ := one_mul _
  have tB : Tendsto (fun k => ‖bStab (y k)‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp tB2
    simp only [Real.sqrt_zero] at this
    exact this.congr fun k => by simp [Function.comp,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨tB,?_⟩
  have lim : Tendsto (fun k => 2*‖bStab (y k)‖+ε k^2*D+‖z k‖) atTop (𝓝 0) := by
    simpa using ((tB.const_mul 2).add (te.mul_const D)).add tz
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) lim
  have b := stable_skew_bound (K:=-kMap (energyRoot (n k) (M k) (ε k))) (bStab (n:=n k) (M:=M k)) (eq k)
  rw [ContinuousLinearMap.neg_apply,norm_neg] at b
  refine b.trans ?_
  have b1 : ‖(bStab : QSpace (n k) (M k) →L[ℝ] _)‖*‖bStab (y k)‖ ≤ 2*‖bStab (y k)‖ :=
    mul_le_mul_of_nonneg_right bStab_norm (norm_nonneg _)
  have b2 : ‖ε k^2 • dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)‖ ≤ ε k^2*D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (dbd k) (sq_nonneg _)
  exact add_le_add (add_le_add b1 b2) le_rfl

/-- **The energy chain in exact coordinates** (`stable_chain` with `K=-K_0`,
`S=-K_0^{-1}E`, `B=B_0`). -/
theorem exact_chain (hn0 : ∀ k,0<n k) {ℓ C : ℝ} (hℓ : 0<ℓ) (hC : 0 ≤ C)
    (nε : Tendsto (fun k => (n k:ℝ)*ε k^2) atTop (𝓝 ℓ))
    (E S : ∀ k,QSpace (n k) (M k) →L[ℝ] QSpace (n k) (M k))
    (hSK : ∀ k,(S k).comp (kMap (energyRoot (n k) (M k) (ε k)))=E k) (hSE : ∀ k,(S k).comp (E k)=S k)
    (hS : ∀ k,ContinuousLinearMap.adjoint (S k)=-S k) (hSN : ∀ k,‖S k‖ ≤ C*((n k:ℝ)+1))
    (hBS : ∀ k,‖bMap.comp (S k)‖ ≤ C*Real.sqrt ((n k:ℝ)+1)) (hT : ∀ k,tMap.comp (S k)=(S k).comp tMap)
    (y z : ∀ k,QSpace (n k) (M k)) (hy : ∀ k,‖y k‖=1)
    (eq : ∀ k,-(-kMap (energyRoot (n k) (M k) (ε k))) (y k)+ContinuousLinearMap.adjoint bStab (bStab (y k))+
        ε k^2 • dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)=z k)
    (hz : Tendsto (fun k => (n k:ℝ)*‖z k‖) atTop (𝓝 0)) {D : ℝ}
    (dbd : ∀ k,‖dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)‖ ≤ D)
    (ret : ∀ δ>0,∀ᶠ k in atTop,-δ ≤ ⟪y k,dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)⟫_ℝ)
    (eqcase : Tendsto (fun k => ⟪y k,dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)⟫_ℝ) atTop (𝓝 0) →
      Tendsto (fun k => ‖E k (dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k))‖) atTop (𝓝 0)) :
    Tendsto (fun k => ⟪y k,dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)⟫_ℝ) atTop (𝓝 0) ∧
      Tendsto (fun k => (n k:ℝ)*‖bStab (y k)‖^2) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖E k (y k)‖) atTop (𝓝 0) := by
  set C' := 2+Real.sqrt 2*C
  have s2 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have hC' : 0 ≤ C' := by positivity
  have CC : C ≤ C' := by simp only [C']; nlinarith
  refine stable_chain (V:=fun k => QSpace (n k) (M k))
    (fun k => -kMap (energyRoot (n k) (M k) (ε k))) E (fun k => -S k) (fun k => bStab)
    (fun k v => kMap_neg_skew (n:=n k) (M:=M k) (ε:=ε k) v) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    (fun k => (n k:ℝ)) (fun k => (n k:ℝ)+1) ε hℓ hC' (fun k => Nat.cast_pos.mpr (hn0 k))
    (fun k => by positivity) nε (fun k => ?_) (fun k => ?_) (fun k => ?_) y
    (fun k => dVec (n:=n k) (M:=M k) (hε k) (hs k) (y k)) z hy eq hz ⟨D,dbd⟩ ret eqcase
  · rw [ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_neg,neg_neg,hSK]
  · rw [ContinuousLinearMap.neg_comp,hSE]
  · rw [map_neg,hS]
  · have : (1:ℝ) ≤ n k := Nat.one_le_cast.mpr (hn0 k)
    have : 2 ≤ C' := by simp only [C']; nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  · rw [norm_neg]; exact (hSN k).trans (mul_le_mul_of_nonneg_right CC (by positivity))
  · rw [ContinuousLinearMap.comp_neg,norm_neg]
    refine (bStab_comp (hT k)).trans ?_
    calc Real.sqrt 2*‖bMap.comp (S k)‖ ≤ Real.sqrt 2*(C*Real.sqrt ((n k:ℝ)+1)) :=
          mul_le_mul_of_nonneg_left (hBS k) (Real.sqrt_nonneg _)
      _ ≤ C'*Real.sqrt ((n k:ℝ)+1) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simp only [C']; linarith) (Real.sqrt_nonneg _)

end seq

end
end SlabHeat3D.EulerSum
