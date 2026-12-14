import SlabHeat3D.Bonded.CutCovariance

/-! # M3, Lemma st-symbol: the mixed insertion

Paper (proof of Lemma st-symbol): "Each step inserts the cumulant of a
local squared bond, and the mixed derivative one more quartic insertion
... Summing over the insertion and the cut bonds, with part of the
diameter paying the distance of the two points and part the distance of
the first point to the nearest cut bond".

The mixed derivative of `μ[q_i^p q_j]` in the cut strength and the
quartic coefficient is a sum of the three-group connected functions
`U(q_i^p q_j, q_z^4, q_x q_y)` with `x,y` the ends of a cut bond. Every
bipartition of the four points `i,j,z,{x,y}` makes `U` small: either the
groups factorize, or an odd group of labels has zero mean. Some
bipartition is wide, so `U` pays a fixed fraction of
`d(i,j)+d(i,x)+d(i,z)`.
-/

namespace SlabHeat3D.Bonded
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- If every cut of a finite metric space has a short crossing pair, all
distances are short. -/
theorem wide_cut {α : Type*} [Fintype α] [DecidableEq α] (dd : α → α → ℝ)
    (tri : ∀ x y z,dd x z≤dd x y+dd y z) (self : ∀ x,dd x x=0) {T : ℝ} (hT : 0<T)
    (h : ∀ S : Finset α,S.Nonempty → S≠univ → ∃ a ∈ S,∃ b ∉ S,dd a b<T) (x y : α) :
    dd x y<Fintype.card α*T := by
  let B : ℕ → Finset α := fun k => univ.filter fun q => dd x q<k*T
  have mono : ∀ k,B k ⊆ B (k+1) := fun k q hq => by
    simp only [B,mem_filter,mem_univ,true_and] at hq ⊢; push_cast; linarith
  have grow : ∀ k,B (k+1)=univ ∨ k+1≤(B (k+1)).card := by
    intro k
    induction k with
    | zero => right; exact Finset.card_pos.mpr ⟨x,by simp [B,self,hT]⟩
    | succ k ih =>
      rcases ih with e|c
      · left; exact eq_univ_of_forall fun q => mono (k+1) (e ▸ mem_univ q)
      · by_cases e : B (k+1+1)=univ
        · left; exact e
        · right
          have ne : (B (k+1)).Nonempty := card_pos.mp (by omega)
          have ne' : B (k+1)≠univ := fun e' => e (eq_univ_of_forall fun q => mono (k+1) (e' ▸ mem_univ q))
          obtain ⟨a,ha,b,hb,hab⟩ := h (B (k+1)) ne ne'
          have hb' : b ∈ B (k+1+1) := by
            simp only [B,mem_filter,mem_univ,true_and] at ha ⊢; push_cast at ha ⊢
            linarith [tri x a b]
          have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset (mono (k+1))).mpr ⟨b,hb',hb⟩)
          omega
  have hm : 0<Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨k,hk⟩ : ∃ k,Fintype.card α=k+1 := ⟨_,(Nat.succ_pred_eq_of_pos hm).symm⟩
  have : B (k+1)=univ := by
    rcases grow k with e|c
    · exact e
    · exact eq_univ_of_card _ (le_antisymm (card_le_univ _) (hk ▸ c))
  have hy : y ∈ B (k+1) := this ▸ mem_univ y
  simp only [B,mem_filter,mem_univ,true_and] at hy
  rw [hk]; exact hy

variable {n M : ℕ} [NeZero M] [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "J₀" => Set.Icc (0:ℝ) 1

/-- Degrees of the five labels `q_i^p, q_j, q_z^4, q_x, q_y`. -/
def ursDeg (p : ℕ) (k : Fin 5) : ℕ := if k=0 then p else if k=2 then 4 else 1

theorem ursDeg_le {p : ℕ} (hp4 : p≤4) (k : Fin 5) : ursDeg p k≤4 := by
  unfold ursDeg; split_ifs <;> omega

def ursLabels (p : ℕ) (s : Fin 5 → I) : Fin 5 → Ph → ℝ := fun k x => x.1 (s k)^ursDeg p k

def ursMom (ν g ε : ℝ) (c : Field n M) (h : ℝ) (p : ℕ) (s : Fin 5 → I) (T : Finset (Fin 5)) : ℝ :=
  labelMoment (staticLaw ν g ε c h) (ursLabels p s) T

/-- The three-group connected function of `{0,1}`, `{2}`, `{3,4}`, as a
polynomial in the moments. -/
def ursPoly (f : Finset (Fin 5) → ℝ) : ℝ :=
  f {0,1,2,3,4}-f {0,1,2}*f {3,4}-f {0,1,3,4}*f {2}-f {0,1}*f {2,3,4}+2*f {0,1}*f {2}*f {3,4}

def ursell (ν g ε : ℝ) (c : Field n M) (h : ℝ) (p : ℕ) (s : Fin 5 → I) : ℝ :=
  ursPoly (ursMom ν g ε c h p s)

/-- The points of the labels: `x,y` form one point. -/
def ursPt (k : Fin 5) : Fin 4 := ![0,1,2,3,3] k

/-- The moments split along a cut of the points. -/
def ursSplit (f : Finset (Fin 5) → ℝ) (S : Finset (Fin 4)) (T : Finset (Fin 5)) : ℝ :=
  f (T.filter fun k => ursPt k ∈ S)*f (T.filter fun k => ursPt k ∉ S)

theorem ursPoly_close (f g : Finset (Fin 5) → ℝ) {B δ : ℝ} (hB : 1≤B) (hf : ∀ T,|f T|≤B)
    (hg : ∀ T,|g T|≤B) (hfg : ∀ T,|f T-g T|≤δ) : |ursPoly f-ursPoly g|≤13*B^2*δ := by
  have δ0 : 0≤δ := (abs_nonneg _).trans (hfg ∅)
  have two (a b : Finset (Fin 5)) : |f a*f b-g a*g b|≤2*B*δ := by
    have e : f a*f b-g a*g b=(f a-g a)*f b+g a*(f b-g b) := by ring
    rw [e]
    calc |(f a-g a)*f b+g a*(f b-g b)|≤|f a-g a| *|f b|+|g a| *|f b-g b| := by
          rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
      _ ≤ δ*B+B*δ := add_le_add (mul_le_mul (hfg a) (hf b) (abs_nonneg _) δ0)
          (mul_le_mul (hg a) (hfg b) (abs_nonneg _) (by linarith))
      _ = 2*B*δ := by ring
  have three (a b e : Finset (Fin 5)) : |f a*f b*f e-g a*g b*g e|≤3*B^2*δ := by
    have k : f a*f b*f e-g a*g b*g e=(f a*f b-g a*g b)*f e+g a*g b*(f e-g e) := by ring
    rw [k]
    have gab : |g a*g b|≤B*B := by rw [abs_mul]; exact mul_le_mul (hg a) (hg b) (abs_nonneg _) (by linarith)
    calc |(f a*f b-g a*g b)*f e+g a*g b*(f e-g e)|
        ≤ |f a*f b-g a*g b| *|f e|+|g a*g b| *|f e-g e| := by
          rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
      _ ≤ 2*B*δ*B+B*B*δ := add_le_add (mul_le_mul (two a b) (hf e) (abs_nonneg _) (by positivity))
          (mul_le_mul gab (hfg e) (abs_nonneg _) (by positivity))
      _ = 3*B^2*δ := by ring
  have e : ursPoly f-ursPoly g=(f {0,1,2,3,4}-g {0,1,2,3,4})-(f {0,1,2}*f {3,4}-g {0,1,2}*g {3,4})-
      (f {0,1,3,4}*f {2}-g {0,1,3,4}*g {2})-(f {0,1}*f {2,3,4}-g {0,1}*g {2,3,4})+
      2*(f {0,1}*f {2}*f {3,4}-g {0,1}*g {2}*g {3,4}) := by unfold ursPoly; ring
  rw [e]
  have a1 := hfg {0,1,2,3,4}
  have a2 := two {0,1,2} {3,4}
  have a3 := two {0,1,3,4} {2}
  have a4 := two {0,1} {2,3,4}
  have a5 := three {0,1} {2} {3,4}
  have hBB : B≤B^2 := by nlinarith
  have s1 := abs_sub (f {0,1,2,3,4}-g {0,1,2,3,4}) (f {0,1,2}*f {3,4}-g {0,1,2}*g {3,4})
  have s2 := abs_sub ((f {0,1,2,3,4}-g {0,1,2,3,4})-(f {0,1,2}*f {3,4}-g {0,1,2}*g {3,4}))
    (f {0,1,3,4}*f {2}-g {0,1,3,4}*g {2})
  have s3 := abs_sub ((f {0,1,2,3,4}-g {0,1,2,3,4})-(f {0,1,2}*f {3,4}-g {0,1,2}*g {3,4})-
    (f {0,1,3,4}*f {2}-g {0,1,3,4}*g {2})) (f {0,1}*f {2,3,4}-g {0,1}*g {2,3,4})
  have s4 := abs_add_le ((f {0,1,2,3,4}-g {0,1,2,3,4})-(f {0,1,2}*f {3,4}-g {0,1,2}*g {3,4})-
    (f {0,1,3,4}*f {2}-g {0,1,3,4}*g {2})-(f {0,1}*f {2,3,4}-g {0,1}*g {2,3,4}))
    (2*(f {0,1}*f {2}*f {3,4}-g {0,1}*g {2}*g {3,4}))
  rw [abs_mul,abs_two] at s4
  nlinarith

theorem fin4_subsets (S : Finset (Fin 4)) :
    S ∈ ({∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},
      {0,1,2,3}} : Finset (Finset (Fin 4))) := by
  revert S; decide

/-- On every proper cut the split polynomial vanishes: the groups
factorize or an odd set of labels has zero mean. -/
theorem urs_split_zero (f : Finset (Fin 5) → ℝ) (h0 : f ∅=1)
    (hodd : ∀ T : Finset (Fin 5),(T.filter fun k => ¬k=2).card % 2=1 → f T=0)
    (S : Finset (Fin 4)) (hne : S.Nonempty) (hnu : S≠univ) : ursPoly (ursSplit f S)=0 := by
  have hu : (univ : Finset (Fin 4))={0,1,2,3} := by decide
  have z (T : Finset (Fin 5)) (hT : (T.filter fun k => ¬k=2).card % 2=1) : f T=0 := hodd T hT
  have mem := fin4_subsets S
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd hne (by simp)
  all_goals first
    | exact absurd hu hnu
    | (simp only [ursPoly,ursSplit,ursPt]
       simp (disch := decide) [Finset.filter_insert,Finset.filter_singleton,z,h0]
       try ring)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
variable (p : ℕ) (hp : Odd p) (hp4 : p≤4)
local notation "Λ" => staticLaw ν g ε c h
local notation "m" => ursMom ν g ε c h p
local notation "a" => slabDecayRate ν g
local notation "d" => slabDistance

include hν hg he hc hh in
theorem urs_empty (s : Fin 5 → I) : m s ∅=1 := by
  letI := static_probability hν hg he c hc hh
  simp [ursMom,labelMoment]

include hν hg he hc hh hp in
theorem urs_odd (s : Fin 5 → I) (T : Finset (Fin 5)) (hT : (T.filter fun k => ¬k=2).card % 2=1) :
    m s T=0 := by
  have sg : ∀ k : Fin 5,(-1:ℝ)^ursDeg p k=if k=2 then 1 else -1 := by
    intro k; unfold ursDeg
    split_ifs with h1 h2 h2
    · subst h1; exact absurd h2 (by decide)
    · exact hp.neg_one_pow
    · norm_num
    · norm_num
  have key : ∀ x : Ph,(∏ k ∈ T,(-x.1 (s k))^ursDeg p k)=-∏ k ∈ T,x.1 (s k)^ursDeg p k := by
    intro x
    simp_rw [neg_pow (x.1 _)]
    rw [Finset.prod_mul_distrib]
    simp_rw [sg]
    rw [Finset.prod_ite,Finset.prod_const_one,one_mul,Finset.prod_const,
      (Nat.odd_iff.mpr hT).neg_one_pow]
    ring
  have e := static_neg hν hg he c hc hh (fun x => ∏ k ∈ T,x.1 (s k)^ursDeg p k)
  change (∫ x,∏ k ∈ T,(-x.1 (s k))^ursDeg p k ∂Λ)=_ at e
  simp only [key,integral_neg] at e
  unfold ursMom labelMoment ursLabels
  linarith

/-- The moment bound for five labels. -/
def ursMomBound (ν : ℝ) : ℝ := max 1 (siteMomentCost ν 4 5)^5

theorem ursMomBound_ge (ν : ℝ) : 1≤ursMomBound ν := one_le_pow₀ (le_max_left _ _)

include hν hg he hc hh hp4 in
theorem urs_bound (s : Fin 5 → I) (T : Finset (Fin 5)) : |m s T|≤ursMomBound ν := by
  have b := site_subset_moment hν hg he c hc hh (by norm_num : (0:ℝ)≤4) s (ursLabels p s)
    (fun k => site_power_test (s k) _ (ursDeg_le hp4 k)) T (r:=5)
    ((card_le_univ T).trans_eq (Fintype.card_fin 5))
  refine b.trans ?_
  have hB : 0≤siteMomentCost ν 4 5 := site_cost_nonneg ν (by norm_num) 5
  exact (pow_le_pow_left₀ hB (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) ((card_le_univ T).trans_eq (Fintype.card_fin 5)))

/-- The constant of one splitting of five labels. -/
def ursSplitConst (ν g : ℝ) : ℝ := (slabGreenBound ν g+1)*(5:ℝ)^2*ursMomBound ν

include hν hg he hc hh hp4 in
theorem urs_split_err (s : Fin 5 → I) (S : Finset (Fin 4)) (L : ℝ)
    (sep : ∀ k l,ursPt k ∈ S → ursPt l ∉ S → L≤d (s k) (s l)) (T : Finset (Fin 5)) :
    |m s T-ursSplit (m s) S T|≤ursSplitConst ν g*Real.exp (-a*L) := by
  set u := T.filter fun k => ursPt k ∈ S
  set v := T.filter fun k => ursPt k ∉ S
  have huv : Disjoint u v := disjoint_filter_filter_neg _ _ _
  have hT : u ∪ v=T := filter_union_filter_neg_eq _ _
  have b := static_two_group_estimate hν hg he c hc hh (by norm_num : (0:ℝ)≤4) s
    (ursLabels p s) (fun k => site_power_test (s k) _ (ursDeg_le hp4 k)) (r:=5)
    (static_gradient_covariance hν hg he c hc hh) slabDistance slab_distance_self
    (slab_decay_pos hν hg).le (slab_green_bound_pos hν hg).le
    (slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=0) (fun _ => le_rfl))
    u v ((card_le_univ u).trans_eq (Fintype.card_fin 5)) ((card_le_univ v).trans_eq (Fintype.card_fin 5))
    huv L (fun k hk l hl => sep k l (mem_filter.mp hk).2 (mem_filter.mp hl).2)
  rw [hT] at b
  refine (le_of_eq_of_le (by rfl) b).trans ?_
  have hB : 0≤siteMomentCost ν 4 5 := site_cost_nonneg ν (by norm_num) 5
  have k : u.card+v.card≤5 := by rw [← card_union_of_disjoint huv]; exact (card_le_univ _).trans_eq (Fintype.card_fin 5)
  have mm : siteMomentCost ν 4 5^(u.card+v.card)≤ursMomBound ν :=
    (pow_le_pow_left₀ hB (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) k)
  have := slab_green_bound_pos hν hg
  unfold ursSplitConst
  have e : 0≤(slabGreenBound ν g+1)*((5:ℕ):ℝ)^2*Real.exp (-a*L) := by positivity
  calc (slabGreenBound ν g+1)*((5:ℕ):ℝ)^2*Real.exp (-a*L)*siteMomentCost ν 4 5^(u.card+v.card)
      ≤ (slabGreenBound ν g+1)*((5:ℕ):ℝ)^2*Real.exp (-a*L)*ursMomBound ν :=
        mul_le_mul_of_nonneg_left mm e
    _ = _ := by push_cast; ring

/-- The constant of the three-group bound. -/
def ursConst (ν g : ℝ) : ℝ := 13*(ursMomBound ν^2)^2*ursSplitConst ν g

include hν hg he hc hh hp hp4 in
theorem ursell_cut (s : Fin 5 → I) (S : Finset (Fin 4)) (hne : S.Nonempty) (hnu : S≠univ) (L : ℝ)
    (sep : ∀ k l,ursPt k ∈ S → ursPt l ∉ S → L≤d (s k) (s l)) :
    |ursell ν g ε c h p s|≤ursConst ν g*Real.exp (-a*L) := by
  have B1 := ursMomBound_ge ν
  have hf (T) : |m s T|≤ursMomBound ν^2 :=
    (urs_bound hν hg he c hc hh p hp4 s T).trans (by nlinarith)
  have hg' (T) : |ursSplit (m s) S T|≤ursMomBound ν^2 := by
    unfold ursSplit; rw [abs_mul,sq]
    exact mul_le_mul (urs_bound hν hg he c hc hh p hp4 s _) (urs_bound hν hg he c hc hh p hp4 s _)
      (abs_nonneg _) (by linarith)
  have cl := ursPoly_close (m s) (ursSplit (m s) S) (by nlinarith) hf hg'
    (urs_split_err hν hg he c hc hh p hp4 s S L sep)
  rw [urs_split_zero (m s) (urs_empty hν hg he c hc hh p s) (urs_odd hν hg he c hc hh p hp s) S hne hnu,
    sub_zero] at cl
  unfold ursell ursConst
  calc |ursPoly (m s)|≤13*(ursMomBound ν^2)^2*(ursSplitConst ν g*Real.exp (-a*L)) := cl
    _ = _ := by ring

include hν hg he hc hh hp hp4 in
/-- **The three-group connected function pays a twelfth of
`d(i,j)+d(i,x)+d(i,z)`** (`x,y` neighbours). -/
theorem ursell_decay (s : Fin 5 → I) (hxy : d (s 3) (s 4)≤1) :
    |ursell ν g ε c h p s|≤ursConst ν g*Real.exp (2*a)*
      Real.exp (-a*(d (s 0) (s 1)+d (s 0) (s 3)+d (s 0) (s 2))/12) := by
  have a0 := (slab_decay_pos hν hg).le
  have tri := slab_distance_triangle (n:=n) (M:=M)
  have cm := slab_distance_comm (n:=n) (M:=M)
  have nn := slab_distance_nonneg (n:=n) (M:=M)
  let pt : Fin 4 → I := fun q => s q.castSucc
  set SS := d (s 0) (s 1)+d (s 0) (s 3)+d (s 0) (s 2)
  set T := SS/12
  obtain ⟨S,hne,hnu,hS⟩ : ∃ S : Finset (Fin 4),S.Nonempty ∧ S≠univ ∧
      ∀ x ∈ S,∀ y ∉ S,T≤d (pt x) (pt y) := by
    by_cases hT : 0<T
    · by_contra hc'
      push_neg at hc'
      have w := wide_cut (fun x y => d (pt x) (pt y)) (fun x y z => tri _ _ _)
        (fun x => slab_distance_self _) hT (fun S h1 h2 => by
          obtain ⟨x,hx,y,hy,hl⟩ := hc' S h1 h2; exact ⟨x,hx,y,hy,hl⟩)
      simp only [Fintype.card_fin] at w
      have w1 := w 0 1; have w2 := w 0 3; have w3 := w 0 2
      simp only [pt] at w1 w2 w3
      have : SS<12*T := by
        simp only [SS]
        have e1 : (Fin.castSucc (0:Fin 4))=0 := rfl
        have e2 : (Fin.castSucc (1:Fin 4))=1 := rfl
        have e3 : (Fin.castSucc (2:Fin 4))=2 := rfl
        have e4 : (Fin.castSucc (3:Fin 4))=3 := rfl
        rw [e1,e2] at w1; rw [e1,e4] at w2; rw [e1,e3] at w3
        push_cast at w1 w2 w3; linarith
      simp only [T] at this; linarith
    · refine ⟨{0},by simp,by decide,fun x _ y _ => (not_lt.mp hT).trans (nn _ _)⟩
  have close (k : Fin 5) : d (s k) (pt (ursPt k))≤1 := by
    fin_cases k
    · simp [pt,ursPt,slab_distance_self]
    · simp [pt,ursPt,slab_distance_self]
    · simp [pt,ursPt,slab_distance_self]
    · simp [pt,ursPt,slab_distance_self]
    · simp only [pt,ursPt]; rw [cm]; simpa using hxy
  have sep (k l : Fin 5) (hk : ursPt k ∈ S) (hl : ursPt l ∉ S) : T-2≤d (s k) (s l) := by
    have h1 := hS _ hk _ hl
    have t1 := tri (pt (ursPt k)) (s k) (s l)
    have t2 := tri (s k) (s l) (pt (ursPt l))
    have c1 := close k; have c2 := close l
    rw [cm (pt (ursPt k)) (s k)] at t1
    have t3 := tri (s k) (s l) (pt (ursPt l))
    have t4 := tri (pt (ursPt k)) (s k) (pt (ursPt l))
    rw [cm (pt (ursPt k)) (s k)] at t4
    rw [cm (s l) (pt (ursPt l))] at t3
    linarith
  refine (ursell_cut hν hg he c hc hh p hp hp4 s S hne hnu (T-2) sep).trans ?_
  have C0 : 0≤ursConst ν g := by
    unfold ursConst ursSplitConst
    have := slab_green_bound_pos hν hg; have := ursMomBound_ge ν; positivity
  rw [mul_assoc (ursConst ν g),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ C0
  apply Real.exp_le_exp.mpr
  simp only [T]; nlinarith

end
end SlabHeat3D.Bonded
