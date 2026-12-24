import SlabHeat3D.M4P1Form

/-!
# M4, (P1): localization on normal blocks

directional.tex, (P1): "freeze `x` on normal blocks of length `⌊√n⌋` with a smooth partition of
unity". The localization identity `⟨y,Ay⟩=∑_b⟨χ_by,Aχ_by⟩+∑_{x,z}y_xA_{xz}y_z·\frac12∑_b(χ_b(x)-χ_b(z))^2`
holds for any matrix when `∑_bχ_b^2=1`; the partition `χ_b(u)=\sin(\frac π2τ(u-b+1))\cos(\frac π2τ(u-b))`,
`τ=\mathrm{clamp}_{[0,1]}`, has `∑_bχ_b^2=1`, is `π`-Lipschitz and vanishes off `(b-1,b+1)`.
-/

namespace SlabHeat3D
open Finset Real
noncomputable section

/-- **The localization identity.** -/
theorem ims {X B : Type*} [Fintype X] [Fintype B] (A : Matrix X X ℝ) (χ : B → X → ℝ)
    (hχ : ∀ x,∑ b,χ b x^2=1) (y : X → ℝ) :
    bil A y y=∑ b,bil A (fun x => χ b x*y x) (fun x => χ b x*y x)+
      ∑ x,∑ z,y x*A x z*y z*((1/2)*∑ b,(χ b x-χ b z)^2) := by
  have key : ∀ x z,y x*A x z*y z=∑ b,(χ b x*y x)*A x z*(χ b z*y z)+
      y x*A x z*y z*((1/2)*∑ b,(χ b x-χ b z)^2) := by
    intro x z
    have e : ∑ b,(χ b x-χ b z)^2=∑ b,χ b x^2+∑ b,χ b z^2-2*∑ b,χ b x*χ b z := by
      rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]; exact sum_congr rfl fun b _ => by ring
    have e2 : ∑ b,(χ b x*y x)*A x z*(χ b z*y z)=(∑ b,χ b x*χ b z)*(y x*A x z*y z) := by
      rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
    rw [e,hχ,hχ,e2]; ring
  unfold bil
  rw [sum_congr rfl fun x _ => sum_congr rfl fun z _ => key x z]
  simp only [sum_add_distrib]
  congr 1
  rw [show (∑ x,∑ z,∑ b,(χ b x*y x)*A x z*(χ b z*y z))=∑ x,∑ b,∑ z,(χ b x*y x)*A x z*(χ b z*y z) from
    sum_congr rfl fun x _ => sum_comm,sum_comm]

/-- The clamp to `[0,1]`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_lip (a b : ℝ) : |clamp01 a-clamp01 b| ≤ |a-b| := by
  unfold clamp01
  have h1 := abs_max_sub_max_le_max (0:ℝ) (min a 1) 0 (min b 1)
  have h2 := abs_min_sub_min_le_max a 1 b 1
  simp only [sub_self,abs_zero,sub_self] at h1 h2
  rw [max_eq_right (abs_nonneg (min a 1-min b 1))] at h1
  rw [max_eq_left (abs_nonneg (a-b))] at h2
  linarith

/-- The partition `χ_b(u)`. -/
def pouChi (b : ℕ) (u : ℝ) : ℝ := sin (π/2*clamp01 (u-b+1))*cos (π/2*clamp01 (u-b))

theorem sin_cos_lip (a b : ℝ) : |sin (π/2*clamp01 a)-sin (π/2*clamp01 b)| ≤ π/2*|a-b| ∧
    |cos (π/2*clamp01 a)-cos (π/2*clamp01 b)| ≤ π/2*|a-b| := by
  have hc := clamp01_lip a b
  have hp : 0 ≤ π/2 := by positivity
  have k : |π/2*clamp01 a-π/2*clamp01 b| ≤ π/2*|a-b| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left hc hp
  exact ⟨(Real.abs_sin_sub_sin_le _ _).trans k,(Real.abs_cos_sub_cos_le _ _).trans k⟩

theorem pouChi_lip (b : ℕ) (u u' : ℝ) : |pouChi b u-pouChi b u'| ≤ π*|u-u'| := by
  unfold pouChi
  obtain ⟨s1,-⟩ := sin_cos_lip (u-b+1) (u'-b+1)
  obtain ⟨-,c1⟩ := sin_cos_lip (u-b) (u'-b)
  have e1 : u-b+1-(u'-b+1)=u-u' := by ring
  have e2 : u-b-(u'-b)=u-u' := by ring
  rw [e1] at s1; rw [e2] at c1
  set A := sin (π/2*clamp01 (u-b+1)); set A' := sin (π/2*clamp01 (u'-b+1))
  set C := cos (π/2*clamp01 (u-b)); set C' := cos (π/2*clamp01 (u'-b))
  have hA' : |A'| ≤ 1 := abs_sin_le_one _
  have hC : |C| ≤ 1 := abs_cos_le_one _
  have e : A*C-A'*C'=(A-A')*C+A'*(C-C') := by ring
  rw [e]
  calc |(A-A')*C+A'*(C-C')| ≤ (abs (A-A'))*(abs C)+(abs A')*(abs (C-C')) := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul,abs_mul]
    _ ≤ (π/2*|u-u'|)*1+1*(π/2*|u-u'|) := by
        gcongr
    _=π*|u-u'| := by ring

theorem clamp01_of_le_zero {t : ℝ} (h : t ≤ 0) : clamp01 t=0 := by
  unfold clamp01; exact max_eq_left (min_le_of_left_le h)

theorem clamp01_of_one_le {t : ℝ} (h : 1 ≤ t) : clamp01 t=1 := by
  unfold clamp01; rw [min_eq_right h]; norm_num

theorem clamp01_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t=t := by
  unfold clamp01; rw [min_eq_left h1,max_eq_right h0]

/-- `χ_b(u)≠0` only for `b-1<u<b+1`. -/
theorem pouChi_supp {b : ℕ} {u : ℝ} (h : pouChi b u ≠ 0) : (b:ℝ)-1<u ∧ u<b+1 := by
  unfold pouChi at h
  constructor
  · by_contra hc; push Not at hc
    apply h; rw [clamp01_of_le_zero (by linarith),mul_zero,sin_zero,zero_mul]
  · by_contra hc; push Not at hc
    apply h; rw [clamp01_of_one_le (t:=u-b) (by linarith)]
    rw [show π/2*1=π/2 by ring,cos_pi_div_two,mul_zero]

theorem pouChi_bound (b : ℕ) (u : ℝ) : |pouChi b u| ≤ 1 := by
  unfold pouChi; rw [abs_mul]
  exact (mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- **`∑_bχ_b(u)^2=1`** for `0≤u` and `u+1<B`. -/
theorem pouChi_sum {u : ℝ} (hu : 0 ≤ u) {B : ℕ} (hB : u+1<B) : ∑ b ∈ range B,pouChi b u^2=1 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ,m=⌊u⌋₊ := ⟨_,rfl⟩
  have hm1 : (m:ℝ) ≤ u := by rw [hm]; exact Nat.floor_le hu
  have hm2 : u < m+1 := by rw [hm]; exact Nat.lt_floor_add_one u
  have hmB : m+1<B := by
    have : (m:ℝ)+1<B := by linarith
    exact_mod_cast this
  have z : ∀ b ∈ range B,b ≠ m → b ≠ m+1 → pouChi b u^2=0 := by
    intro b _ h1 h2
    by_contra hc
    have hc' : pouChi b u ≠ 0 := fun h0 => hc (by rw [h0]; ring)
    obtain ⟨a1,a2⟩ := pouChi_supp hc'
    have : b=m ∨ b=m+1 := by
      have k1 : (b:ℝ)< m+2 := by linarith
      have k2 : (m:ℝ)<b+1 := by linarith
      have k1' : b< m+2 := by exact_mod_cast k1
      have k2' : m<b+1 := by exact_mod_cast k2
      omega
    rcases this with h|h
    · exact h1 h
    · exact h2 h
  rw [← sum_subset (s₁:={m,m+1}) (by
      intro b hb; simp only [mem_insert,mem_singleton] at hb; rw [mem_range]; omega)
    (fun b hb hb' => by
      simp only [mem_insert,mem_singleton,not_or] at hb'
      exact z b hb hb'.1 hb'.2)]
  rw [sum_pair (by omega)]
  have θ0 : 0 ≤ u-m := by linarith
  have θ1 : u-m ≤ 1 := by linarith
  unfold pouChi
  push_cast
  rw [clamp01_of_one_le (t:=u-m+1) (by linarith),clamp01_of_mem θ0 θ1,
    clamp01_of_mem (t:=u-(m+1)+1) (by linarith) (by linarith),clamp01_of_le_zero (t:=u-(m+1)) (by linarith)]
  rw [show u-(m+1)+1=u-m by ring,show π/2*1=π/2 by ring,sin_pi_div_two,mul_zero,cos_zero]
  nlinarith [sin_sq_add_cos_sq (π/2*(u-m))]

/-- **The localization weight**: `\frac12∑_b(χ_b(u)-χ_b(u'))^2≤2π^2(u-u')^2` and `≤2`. -/
theorem pou_weight (u u' : ℝ) (B : ℕ) :
    (1/2)*∑ b ∈ range B,(pouChi b u-pouChi b u')^2 ≤ 2*π^2*(u-u')^2 ∧
    (1/2)*∑ b ∈ range B,(pouChi b u-pouChi b u')^2 ≤ (1/2)*(2*∑ b ∈ range B,pouChi b u^2+2*∑ b ∈ range B,pouChi b u'^2) := by
  constructor
  · -- only the windows of `u` and `u'` contribute
    set W := (range B).filter fun b => pouChi b u ≠ 0 ∨ pouChi b u' ≠ 0
    have hsub : ∀ b ∈ range B,b ∉ W → (pouChi b u-pouChi b u')^2=0 := by
      intro b hb hW
      simp only [W,mem_filter,not_and,not_or,not_not] at hW
      obtain ⟨h1,h2⟩ := hW hb
      rw [h1,h2]; ring
    rw [← sum_subset (filter_subset _ _) hsub]
    have hW : W ⊆ ((range B).filter fun b => pouChi b u ≠ 0) ∪ ((range B).filter fun b => pouChi b u' ≠ 0) := by
      intro b hb; simp only [W,mem_filter,mem_union] at hb ⊢; tauto
    have card1 : ∀ v : ℝ,((range B).filter fun b => pouChi b v ≠ 0).card ≤ 2 := by
      intro v
      by_cases hv : 0 ≤ v
      · refine (card_le_card (t:={⌊v⌋₊,⌊v⌋₊+1}) ?_).trans (card_insert_le _ _)
        intro b hb
        simp only [mem_filter] at hb
        obtain ⟨a1,a2⟩ := pouChi_supp hb.2
        have f1 := Nat.floor_le hv; have f2 := Nat.lt_floor_add_one v
        have k1 : (b:ℝ)<⌊v⌋₊+2 := by linarith
        have k2 : (⌊v⌋₊:ℝ)<b+1 := by linarith
        have k1' : b<⌊v⌋₊+2 := by exact_mod_cast k1
        have k2' : ⌊v⌋₊<b+1 := by exact_mod_cast k2
        simp only [mem_insert,mem_singleton]; omega
      · refine (card_le_card (t:={0}) ?_).trans (by simp)
        intro b hb
        simp only [mem_filter] at hb
        obtain ⟨a1,-⟩ := pouChi_supp hb.2
        have : (b:ℝ)<1 := by linarith
        have : b<1 := by exact_mod_cast this
        simp only [mem_singleton]; omega
    have hcard : (W.card:ℝ) ≤ 4 := by
      have := (card_le_card hW).trans (card_union_le _ _)
      have h4 : W.card ≤ 4 := by linarith [card1 u,card1 u']
      exact_mod_cast h4
    have term : ∀ b ∈ W,(pouChi b u-pouChi b u')^2 ≤ π^2*(u-u')^2 := fun b _ => by
      have := pouChi_lip b u u'
      rw [← sq_abs]
      calc |pouChi b u-pouChi b u'|^2 ≤ (π*|u-u'|)^2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _=π^2*(u-u')^2 := by rw [mul_pow,sq_abs]
    have := sum_le_sum term
    rw [sum_const,nsmul_eq_mul] at this
    have p0 : 0 ≤ π^2*(u-u')^2 := by positivity
    nlinarith
  · have : ∀ b,(pouChi b u-pouChi b u')^2 ≤ 2*pouChi b u^2+2*pouChi b u'^2 := fun b => by
      nlinarith [sq_nonneg (pouChi b u+pouChi b u')]
    have := sum_le_sum fun b (_ : b ∈ range B) => this b
    rw [sum_add_distrib,← mul_sum,← mul_sum] at this
    linarith

end
end SlabHeat3D
