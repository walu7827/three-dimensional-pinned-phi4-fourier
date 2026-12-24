import SlabHeat3D.M4GrLoc2
import SlabHeat3D.M4RetOpen
import SlabHeat3D.M4SymbolReal
import SlabHeat3D.M4RetFlow
import SlabHeat3D.M4PeriodicCost

/-!
# M4, le:dir-return: the periodic position line of a polarization-diagonal propagation

directional.tex, proof of le:dir-return: "Below `T_*` change the marked leg to bare periodic
propagation"; on the torus the weighted propagation `S P(t)` acts on the eigenbasis by the
multiplier `σ_s(k)e^{isΩt}`. Any `E` with `LeftEig pe E μ` has the spectral form
`E=∑_βe_βμ_β\bar e_β^T` (`spec_left`), and its position line `F E F^T` is the inverse transform
`V^{-1}∑_kχ_k(i-j)∑_sμ(k,s)/(2Ω_k²)` (`line_left`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem spec_left {E : Matrix J J ℝ} {μ : SlabGrid n M × Bool → ℂ} (hE : LeftEig pe E μ) (x y : J) :
    (E x y:ℂ)=∑ β,pe β x*μ β*conj (pe β y) := by
  have c := pe_compl (n:=n) (M:=M)
  have e1 : (E x y:ℂ)=∑ w,(∑ β,pe β x*conj (pe β w))*(E w y:ℂ) := by
    simp only [c x,ite_mul,one_mul,zero_mul,sum_ite_eq,Finset.mem_univ,if_true]
  rw [e1]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  have := hE β y
  rw [show ∑ w,pe β x*conj (pe β w)*(E w y:ℂ)=pe β x*∑ w,conj (pe β w)*(E w y:ℂ) by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,this]
  ring

theorem row_pe {ν : ℝ} (hν : 0<ν) (i : I) (β : SlabGrid n M × Bool) :
    ∑ u,(rowsF (bareRoot ν n M)⁻¹ i u:ℂ)*pe β u=
      vc n M*energyPolar β.2 false*(bareFrequency ν (gridPoint 0 β.1):ℂ)⁻¹*slabChar β.1 i := by
  rw [Fintype.sum_sum_type]
  simp only [rowsF,energyPositionRow,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_zero,zero_mul,sum_const_zero,
    add_zero,pe]
  have := inv_char hν β.1 i
  calc ∑ y,((bareRoot ν n M)⁻¹ i y:ℂ)*(vc n M*slabChar β.1 y*energyPolar β.2 false)
      = vc n M*energyPolar β.2 false*∑ y,((bareRoot ν n M)⁻¹ i y:ℂ)*slabChar β.1 y := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [this]; ring

theorem polar_false_sq (s : Bool) : energyPolar s false*conj (energyPolar s false)=1/2 := by
  have q : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  simp only [energyPolar,Bool.false_eq_true,if_false,map_div₀,map_one,Complex.conj_ofReal,
    div_mul_div_comm,q,one_mul]

/-- **The periodic position line of a propagation acting by `μ` on the eigenbasis.** -/
theorem line_left {ν : ℝ} (hν : 0<ν) {E : Matrix J J ℝ} {μ : SlabGrid n M × Bool → ℂ} (hE : LeftEig pe E μ)
    (i j : I) :
    (lineM (bareRoot ν n M)⁻¹ E i j:ℂ)=
      (∑ k : SlabGrid n M,slabChar k (i+-j)*∑ s : Bool,μ (k,s)/(2*(bareFrequency ν (gridPoint 0 k):ℂ)^2))/
        (slabVolume n M:ℂ) := by
  have hv : (slabVolume n M:ℂ) ≠ 0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have hw : ∀ k : SlabGrid n M,(bareFrequency ν (gridPoint 0 k):ℂ) ≠ 0 := fun k =>
    Complex.ofReal_ne_zero.2 (hν.trans_le (omega_ge hν _)).ne'
  have e1 : (lineM (bareRoot ν n M)⁻¹ E i j:ℂ)=∑ β,μ β*(∑ u,(rowsF (bareRoot ν n M)⁻¹ i u:ℂ)*pe β u)*
      conj (∑ w,(rowsF (bareRoot ν n M)⁻¹ j w:ℂ)*pe β w) := by
    simp only [lineM,Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,
      spec_left hE,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
    conv_lhs => enter [2,w]; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun β _ => sum_congr rfl fun w _ => sum_congr rfl fun u _ => by ring
  rw [e1]
  simp only [row_pe hν,map_mul,map_inv₀,Complex.conj_ofReal]
  rw [Fintype.sum_prod_type,eq_div_iff hv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have hc : slabChar k i*conj (slabChar k j)=slabChar k (i+-j) := by
    rw [slab_char_conj,slab_char_add]
  have hvc : conj (vc n M)*vc n M*(slabVolume n M:ℂ)=1 := by
    rw [vc_sq]; field_simp
  have hp := polar_false_sq s
  have := hw k
  calc μ (k,s)*(vc n M*energyPolar s false*(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*slabChar k i)*
        (conj (vc n M)*conj (energyPolar s false)*(bareFrequency ν (gridPoint 0 k):ℂ)⁻¹*conj (slabChar k j))*
        (slabVolume n M:ℂ)
      = μ (k,s)*(slabChar k i*conj (slabChar k j))*(energyPolar s false*conj (energyPolar s false))*
          (conj (vc n M)*vc n M*(slabVolume n M:ℂ))/(bareFrequency ν (gridPoint 0 k):ℂ)^2 := by
        field_simp
    _ = _ := by rw [hc,hp,hvc]; field_simp

/-! ### The three-link periodic kernel on the eigenbasis -/

/-- The entrywise product of three position lines. -/
def cube3 (L : Fin 3 → Matrix I I ℝ) : Matrix I I ℝ := L 0 ⊙ L 1 ⊙ L 2

/-- The three-link kernel `∑_{p,i}b_p∏_l(a_p^TE_la_i)b_i^T`. -/
def kerM3 (A : Matrix I I ℝ) (E : Fin 3 → Matrix J J ℝ) : Matrix J J ℝ :=
  (momT (n:=n) (M:=M))ᵀ*cube3 (fun l => lineM A (E l))*momT

/-- The three-link return `K_3Φ^T`. -/
def retM3 (A : Matrix I I ℝ) (E : Fin 3 → Matrix J J ℝ) (Φ : Matrix J J ℝ) : Matrix J J ℝ := kerM3 A E*Φᵀ

theorem kerM3_apply (A : Matrix I I ℝ) (E : Fin 3 → Matrix J J ℝ) (x y : J) :
    kerM3 A E x y=Sum.elim (fun _ => 0) (fun a => Sum.elim (fun _ => 0) (fun b => cube3 (fun l => lineM A (E l)) a b) y) x := by
  simp only [kerM3,Matrix.mul_apply,Matrix.transpose_apply,momT]
  rcases x with x|a <;> rcases y with y|b <;> simp

/-- The sampled line `V^{-1}∑_kχ_k(z)∑_sμ(k,s)/(2Ω_k²)`. -/
def gl (ν : ℝ) (μ : SlabGrid n M × Bool → ℂ) (z : I) : ℂ :=
  (∑ k : SlabGrid n M,slabChar k z*∑ s : Bool,μ (k,s)/(2*(bareFrequency ν (gridPoint 0 k):ℂ)^2))/
    (slabVolume n M:ℂ)

/-- The grid triple convolution `∑_zχ_k(-z)∏_l g_l(z)`. -/
def triG (ν : ℝ) (μ : Fin 3 → SlabGrid n M × Bool → ℂ) (k : SlabGrid n M) : ℂ :=
  ∑ z : I,slabChar k (-z)*(gl ν (μ 0) z*gl ν (μ 1) z*gl ν (μ 2) z)

theorem polar_pair_tf (s' : Bool) (c : ℂ) : ∑ s : Bool,energyPolar s true*conj (c*energyPolar s false)=0 := by
  have := polar_pair true false
  simp only [Bool.true_eq_false,if_false] at this
  simp only [map_mul]
  calc ∑ s : Bool,energyPolar s true*(conj c*conj (energyPolar s false))
      = conj c*∑ s : Bool,energyPolar s true*conj (energyPolar s false) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [this,mul_zero]

theorem polar_pair_tt (c : ℂ) : ∑ s : Bool,energyPolar s true*conj (c*energyPolar s true)=conj c := by
  have := polar_pair true true
  simp only [if_true] at this
  simp only [map_mul]
  calc ∑ s : Bool,energyPolar s true*(conj c*conj (energyPolar s true))
      = conj c*∑ s : Bool,energyPolar s true*conj (energyPolar s true) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = conj c := by rw [this,mul_one]

/-- **The three-link periodic kernel acts within the polarization pair of `k`** with the symbol
`T(k)\bar e_s(1)e_{s'}(1)`, `T` the grid triple convolution. -/
theorem kerM3_act {ν : ℝ} (hν : 0<ν) {E : Fin 3 → Matrix J J ℝ} {μ : Fin 3 → SlabGrid n M × Bool → ℂ}
    (hE : ∀ l,LeftEig pe (E l) (μ l)) :
    ActL pe (kerM3 (bareRoot ν n M)⁻¹ E) fun β β' =>
      if β'.1=β.1 then triG ν μ β.1*conj (energyPolar β.2 true)*energyPolar β'.2 true else 0 := by
  intro β y
  have hl : ∀ l (a b : I),(lineM (bareRoot ν n M)⁻¹ (E l) a b:ℂ)=gl ν (μ l) (a+-b) := fun l a b => by
    rw [line_left hν (hE l)]; rfl
  rw [Fintype.sum_prod_type,Finset.sum_eq_single β.1 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [if_true]
  rw [Fintype.sum_sum_type]
  simp only [kerM3_apply,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_zero,mul_zero,sum_const_zero,zero_add]
  rcases y with b|b
  · simp only [Sum.elim_inl,Complex.ofReal_zero,mul_zero,sum_const_zero,pe,Sum.elim_inl]
    have := polar_pair_tf false (vc n M*slabChar β.1 b)
    simp only [map_mul] at this ⊢
    calc (0:ℂ) = triG ν μ β.1*conj (energyPolar β.2 true)*∑ s : Bool,energyPolar s true*
          (conj (vc n M)*conj (slabChar β.1 b)*conj (energyPolar s false)) := by
          rw [show ∑ s : Bool,energyPolar s true*(conj (vc n M)*conj (slabChar β.1 b)*conj (energyPolar s false))=0 by
            exact (sum_congr rfl fun _ _ => by ring).trans this]; ring
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · simp only [Sum.elim_inr,pe,map_mul,cube3,Matrix.hadamard_apply,Complex.ofReal_mul,hl]
    have sub : ∑ a : I,conj (slabChar β.1 a)*(gl ν (μ 0) (a+-b)*gl ν (μ 1) (a+-b)*gl ν (μ 2) (a+-b))=
        conj (slabChar β.1 b)*triG ν μ β.1 := by
      rw [triG,mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-b)) _ _ fun a => ?_
      simp only [Equiv.coe_addRight]
      have u : conj (slabChar β.1 b)*slabChar β.1 b=1 := by
        rw [slab_char_conj,← slab_char_add,neg_add_cancel]; simp [slabChar,faceCharacter]
      rw [show -(a+-b)=-a+b by abel,slab_char_add,← slab_char_conj]
      linear_combination (-(conj (slabChar β.1 a)*(gl ν (μ 0) (a+-b)*gl ν (μ 1) (a+-b)*gl ν (μ 2) (a+-b))))*u
    have := polar_pair_tt (vc n M*slabChar β.1 b)
    simp only [map_mul] at this
    calc ∑ a : I,conj (vc n M)*conj (slabChar β.1 a)*conj (energyPolar β.2 true)*
          (gl ν (μ 0) (a+-b)*gl ν (μ 1) (a+-b)*gl ν (μ 2) (a+-b))
        = conj (vc n M)*conj (energyPolar β.2 true)*
          ∑ a : I,conj (slabChar β.1 a)*(gl ν (μ 0) (a+-b)*gl ν (μ 1) (a+-b)*gl ν (μ 2) (a+-b)) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = triG ν μ β.1*conj (energyPolar β.2 true)*(conj (vc n M)*conj (slabChar β.1 b)) := by rw [sub]; ring
      _ = triG ν μ β.1*conj (energyPolar β.2 true)*∑ s : Bool,energyPolar s true*
          (conj (vc n M)*conj (slabChar β.1 b)*conj (energyPolar s true)) := by
          rw [this]
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem perMat_tr {ν : ℝ} (hν : 0<ν) (t : ℝ) : (perMat ν n M t)ᵀ=perMat ν n M (-t) := by
  ext b c
  rw [transpose_apply,perMat,perMat,← mflow_entry_tr,perGen_tr hν,mflow_neg,neg_neg]

theorem perMat_tr_left {ν : ℝ} (hν : 0<ν) (t : ℝ) :
    LeftEig pe (perMat ν n M t)ᵀ fun β => Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν β*t)) := by
  rw [perMat_tr hν]
  have h := perMat_left (n:=n) (M:=M) hν (-t)
  intro β s
  rw [h β s]; push_cast; ring_nf

/-- **The three-link periodic return on the eigenbasis**: within the pair of `k`, the symbol
`T_t(k)\bar e_s(1)e_{s'}(1)e^{-iλ_{k,s'}t}`. -/
theorem retM3_act {ν : ℝ} (hν : 0<ν) {E : Fin 3 → Matrix J J ℝ} {μ : Fin 3 → SlabGrid n M × Bool → ℂ}
    (hE : ∀ l,LeftEig pe (E l) (μ l)) (t : ℝ) :
    ActL pe (retM3 (bareRoot ν n M)⁻¹ E (perMat ν n M t)) fun β β' =>
      (if β'.1=β.1 then triG ν μ β.1*conj (energyPolar β.2 true)*energyPolar β'.2 true else 0)*
        Complex.exp (-(Complex.I*lam (n:=n) (M:=M) ν β'*t)) :=
  actL_mul (kerM3_act hν hE) (perMat_tr_left hν t)

end

end SlabHeat3D
