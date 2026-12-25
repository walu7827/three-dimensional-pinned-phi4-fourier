import SlabHeat3D.M4RetErr

/-!
# M4: le:dir-return, first line on one leg

directional.tex, le:dir-return, first line, on one leg `Y_h`: for a weight `S=[a]+E` whose difference
from the quantized symbol is small as a form up to a face weight and bounded in operator norm,
`⟨v,SD_Tv⟩=-⟨v,[λa]v⟩` up to `ζ‖v‖^2`, the tail `C(1+T)^{-1/6}‖v‖^2` of the friction symbol, a face
band and a face weight (`ret_one`). The pieces: the friction multiplier against `[a]` (`fric_leg`),
the realization error (`real_err`), the tail (`dT_tail`) and `-\mathrm{Re}\,d=λ` (`loss_both208`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem dT_flip {ν : ℝ} (hν : 0<ν) (T : ℝ) (s : Bool) (k : SlabWave) :
    dT ν T (-k) (!s)=conj (dT ν T k s) := by
  show dT ν T (refl1 (refl2 (refl3 k))) (!s)=_
  rw [dT_refl1 hν,dT_refl2 hν,dT_refl3 hν,dT_conj hν]

theorem quantSymC_sub {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (A A' : ι → Bool → SlabWave → ℝ) :
    quantSymC (n:=n) (M:=M) g A-quantSymC g A'=quantSymC g (fun i s k => A i s k-A' i s k) := by
  unfold quantSymC
  rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
  have e : sampleSym (n:=n) (M:=M) (fun s k => A i s k-A' i s k)=fun β => sampleSym (A i) β-sampleSym (A' i) β := by
    funext β; simp [sampleSym]
  rw [e,show (fun β => sampleSym (n:=n) (M:=M) (A i) β-sampleSym (A' i) β)=sampleSym (A i)-sampleSym (A' i) from rfl,
    ← polMat_sub,← smul_sub,Matrix.mul_sub,Matrix.sub_mul]
  congr 1; abel

/-- **The quantized symbol is bounded by its sup**: `|⟨v,[a]v⟩|≤m\frac{b}{2}(1+G^2)‖v‖^2`. -/
theorem quantSymC_bil_le {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) {G : ℝ} (hG : ∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,|g i x| ≤ G)
    (A : ι → Bool → SlabWave → ℝ) {b : ℝ} (hb : 0 ≤ b) (hA : ∀ i s k,|A i s k| ≤ b) (v : J → ℝ) :
    |bil (quantSymC (n:=n) (M:=M) g A) v v| ≤ (Fintype.card ι:ℝ)*((b/2)*(1+G^2))*∑ x,v x^2 := by
  unfold quantSymC
  rw [bil_fsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i,|bil ((1/2:ℝ) • (posJ (g i)*polMat (sampleSym (A i))+polMat (sampleSym (A i))*posJ (g i))) v v| ≤
      (b/2)*(1+G^2)*∑ x,v x^2 := by
    intro i
    rw [symJ_bil]
    have hS : ∀ β,‖sampleSym (n:=n) (M:=M) (A i) β‖ ≤ b := fun β => by
      simp only [sampleSym,Complex.norm_real,Real.norm_eq_abs]; exact hA i _ _
    have gb : ∑ x,(g i ((lay x:ℝ)/n)*v x)^2 ≤ G^2*∑ x,v x^2 := by
      rw [mul_sum]; refine sum_le_sum fun x _ => ?_
      rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have := hG i _ (lay_div_mem x); rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have k1 := polMat_bil_half hS hb one_pos (fun x => g i ((lay x:ℝ)/n)*v x) v
    have k2 := polMat_bil_half hS hb one_pos v (fun x => g i ((lay x:ℝ)/n)*v x)
    simp only [one_mul,div_one] at k1 k2
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have := abs_add_le (bil (polMat (sampleSym (A i))) (fun x => g i ((lay x:ℝ)/n)*v x) v)
      (bil (polMat (sampleSym (A i))) v (fun x => g i ((lay x:ℝ)/n)*v x))
    have V0 : 0 ≤ ∑ x,v x^2 := sum_nonneg fun z _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_left gb (by positivity : (0:ℝ) ≤ b/2)
    nlinarith
  refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem bil_mneg {X : Type*} [Fintype X] (A : Matrix X X ℝ) (y z : X → ℝ) : bil (-A) y z=-bil A y z := by
  unfold bil; simp only [neg_apply,mul_neg,neg_mul,sum_neg_distrib]

theorem quantSymC_tr {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (A : ι → Bool → SlabWave → ℝ) :
    (quantSymC (n:=n) (M:=M) g A)ᵀ=quantSymC g A := by
  unfold quantSymC
  rw [transpose_sum]; refine sum_congr rfl fun i _ => ?_
  have e : (polMat (n:=n) (M:=M) (sampleSym (A i)))ᵀ=polMat (sampleSym (A i)) := by
    rw [polMat_transpose]; congr 1; funext β; simp [sampleSym]
  rw [transpose_smul,transpose_add,transpose_mul,transpose_mul,e,posJ_tr,add_comm]

theorem quantSymC_zero {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) :
    quantSymC (n:=n) (M:=M) g (fun _ _ _ => 0)=0 := by
  unfold quantSymC
  have : polMat (n:=n) (M:=M) (sampleSym (fun _ _ => (0:ℝ)))=0 := by
    ext x y; simp [polMat,polMatC,sampleSym]
  simp [this]

/-- **le:dir-return, first line, on one leg**: `⟨v,SD_Tv⟩+⟨v,[λa]v⟩` is at most
`(ζ+\text{tail})‖v‖^2` plus a face band and a face weight, for every weight `S` whose difference from
`[a]` is a form `≤α‖y‖^2+β‖y‖^2_w` with `α≤α_0` and bounded in operator norm by `E_b`. -/
theorem ret_one {ν : ℝ} (hν : 0<ν) {ι : Type} [Fintype ι] {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G)
    {B : ℝ} (hB : 0 ≤ B) {σ : ℝ} (hσ : 0 ≤ σ) {Eb : ℝ} (hEb0 : 0 ≤ Eb) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ →
    ∃ R N : ℕ,∃ C C1 α0 : ℝ,0 ≤ C ∧ 0 ≤ C1 ∧ 0<α0 ∧ ∀ (g : ι → ℝ → ℝ),
    (∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g i x-g i y| ≤ L*|x-y|) →
    (∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,|g i x| ≤ G) →
    ∀ (A : ι → Bool → SlabWave → ℝ),(∀ i s k,A i (!s) (-k)=A i s k) → (∀ i s k,|A i s k| ≤ B) →
    ∀ n ≥ N,∀ M (_ : NeZero M) (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Sᵀ=S →
    ∀ {α β : ℝ},0 ≤ α → α ≤ α0 → 0 ≤ β →
    (∀ y,|bil (S-quantSymC g A) y y| ≤ α*∑ x,y x^2+β*∑ x,faceWt σ (jSite x)*y x^2) →
    (∀ x y,|bil (S-quantSymC g A) x y| ≤ (Eb/2)*(∑ z,x z^2+∑ z,y z^2)) →
    ∀ v,|bil (S*DT ν T) v v+bil (quantSymC g (fun i s k => A i s k*loss208 ν k)) v v| ≤
      (ζ+(Fintype.card ι:ℝ)*((B*(D*(1+T)^(-(1:ℝ)/6))/2)*(1+G^2)))*∑ x,v x^2+C*bil (faceBand R) v v+
        C1*β*∑ x,faceWt σ (jSite x)*v x^2 := by
  classical
  obtain ⟨D,hD0,hD⟩ := dT_tail hν
  refine ⟨D,hD0,fun {T} hT {ζ} hζ => ?_⟩
  set ρ : Bool → SlabWave → ℂ := fun s k => dT ν T k s
  have hρc : ∀ s,Continuous (ρ s) := fun s => dT_cont hν T s
  have hρf : ∀ s k,ρ (!s) (-k)=conj (ρ s k) := fun s k => dT_flip hν T s k
  obtain ⟨R1,N1,C1',hC1',hF⟩ := fric_leg (ι:=ι) hL hG0 hB ρ hρc hρf (by positivity : (0:ℝ)<ζ/3)
  set ε' := ζ/(3*(Eb+1))
  have hε' : 0<ε' := by positivity
  obtain ⟨H,c,hc⟩ := trig_approx ρ hρc hε'
  set Cs := ∑ e : {e // e ∈ H},∑ s,‖c e s‖
  set R2 : ℕ := H.sup fun e => e.1.natAbs
  have hh : ∀ e : {e // e ∈ H},|(e.1).1| ≤ (R2:ℤ) := fun e => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.le_sup (f:=fun e : ℤ × ℤ × ℤ => e.1.natAbs) e.2
  set m : ℝ := (Fintype.card ι:ℝ)
  set α0 := (2*ζ/3)/(1+4*Cs^2)
  refine ⟨R1,max N1 (2*R2+1),C1',(1/2)*(1+4*Cs^2*Real.exp (σ*R2)),α0,hC1',by positivity,by positivity,?_⟩
  intro g hgL hG A hA hAB n hn M _ S hS α β hα hαα hβ hQ hEb v
  have hR2 : 2*R2<n+1 := by have := le_max_right N1 (2*R2+1); omega
  set Q := quantSymC (n:=n) (M:=M) g A
  set E := S-Q
  have hE : Eᵀ=E := by simp only [E,Q,transpose_sub,hS,quantSymC_tr]
  have hDT : DT (n:=n) (M:=M) ν T=polMat (sampleC ρ) := rfl
  have split : S*DT (n:=n) (M:=M) ν T=Q*polMat (sampleC ρ)+E*polMat (sampleC ρ) := by
    rw [hDT,← Matrix.add_mul]; simp only [E]; abel_nf
  -- the three pieces
  have p1 := hF g hgL hG A hA hAB n (le_of_max_le_left hn) M ‹_› v
  have hτ : ∀ β,‖sampleC (n:=n) (M:=M) ρ β-trigSym c (fun e => e.1) β‖ ≤ ε' := fun β => by
    rw [norm_sub_rev]; exact (hc β.2 (gwv β.1)).le
  have p2 := real_err (n:=n) (M:=M) c (fun e => e.1) hR2 hh hE hα hβ (fun x => faceWt σ (jSite x))
    (fun x => faceWt_nonneg σ _) (fun x z hxz => faceWt_near hσ hxz) hQ hEb0 hEb hε' hτ v
  set b0 := B*(D*(1+T)^(-(1:ℝ)/6))
  have hb0 : 0 ≤ b0 := by positivity
  have tail : ∀ i s k,|A i s k*(ρ s k).re-A i s k*(d206 ν k s).re| ≤ b0 := by
    intro i s k
    rw [← mul_sub,abs_mul]
    refine mul_le_mul (hAB i s k) ?_ (abs_nonneg _) hB
    have := hD T hT k s
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans this
  have p3 := quantSymC_bil_le (n:=n) (M:=M) g hG _ hb0 tail v
  rw [← quantSymC_sub] at p3
  have e3 : quantSymC (n:=n) (M:=M) g (fun i s k => A i s k*(d206 ν k s).re)=
      quantSymC g (fun _ _ _ => 0)-quantSymC g (fun i s k => A i s k*loss208 ν k) := by
    rw [quantSymC_sub]; congr 1; funext i s k; rw [← loss_both208 hν k s]; ring
  rw [e3,quantSymC_zero,zero_sub,bil_sub,bil_mneg] at p3
  rw [split,bil_add,bil_mulRt E]
  set X1 := bil (Q*polMat (sampleC ρ)) v v
  set X2 := bil (quantSymC (n:=n) (M:=M) g (fun i s k => A i s k*(ρ s k).re)) v v
  set X3 := bil (quantSymC (n:=n) (M:=M) g (fun i s k => A i s k*loss208 ν k)) v v
  set X4 := bil E v (polMat (sampleC ρ) *ᵥ v)
  set V := ∑ x,v x^2
  set W := ∑ x,faceWt σ (jSite x)*v x^2
  have hV : 0 ≤ V := sum_nonneg fun z _ => sq_nonneg _
  have hW : 0 ≤ W := sum_nonneg fun z _ => mul_nonneg (faceWt_nonneg σ _) (sq_nonneg _)
  have q1 : Eb*ε' ≤ ζ/3 := by
    simp only [ε']; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith
  have q2 : (1/2)*α*(1+4*Cs^2) ≤ ζ/3 := by
    have : α*(1+4*Cs^2) ≤ 2*ζ/3 := by
      have := mul_le_mul_of_nonneg_right hαα (by positivity : (0:ℝ) ≤ 1+4*Cs^2)
      simp only [α0] at this; rw [div_mul_cancel₀ _ (by positivity)] at this; exact this
    linarith
  have hX : X1+X3=(X1-X2)+(X2-(-X3)) := by ring
  rw [show X1+X4+X3=(X1+X3)+X4 by ring,hX]
  have r1 := abs_add_le ((X1-X2)+(X2-(-X3))) X4
  have r2 := abs_add_le (X1-X2) (X2-(-X3))
  have := mul_le_mul_of_nonneg_right q1 hV
  have := mul_le_mul_of_nonneg_right q2 hV
  have e4 : (Fintype.card ι:ℝ)*((b0/2)*(1+G^2))*V=m*((B*(D*(1+T)^(-(1:ℝ)/6))/2)*(1+G^2))*V := rfl
  nlinarith

end
end SlabHeat3D
