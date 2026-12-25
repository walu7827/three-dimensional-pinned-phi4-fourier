import SlabHeat3D.M4RetTen

/-!
# M4: le:dir-return, first line, with a part paid in operator norm

`ret_split`: as `ret_one`, with a further symmetric part `E_2` of `S-[a]` paid directly in operator
norm against `‖D_T‖≤B_d` (`dT_uniform`): it adds `\frac{e_2}{2}(1+B_d^2)‖v‖^2` and needs no
approximation of the friction symbol. This is the form used for the part `δ_b` of eq:dir-S.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem DT_vec {ν : ℝ} {T Bd : ℝ} (hBd0 : 0 ≤ Bd) (hBd : ∀ k s,‖dT ν T k s‖ ≤ Bd) (v : J → ℝ) :
    ∑ x,(DT (n:=n) (M:=M) ν T *ᵥ v) x^2 ≤ Bd^2*∑ x,v x^2 :=
  polMat_vec (fun β => hBd _ _) hBd0 v

theorem ret_split {ν : ℝ} (hν : 0<ν) {ι : Type} [Fintype ι] {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G)
    {B : ℝ} (hB : 0 ≤ B) {σ : ℝ} (hσ : 0 ≤ σ) {Eb : ℝ} (hEb0 : 0 ≤ Eb) {Bd : ℝ} (hBd0 : 0 ≤ Bd)
    (hBd : ∀ T : ℝ,0 ≤ T → ∀ k s,‖dT ν T k s‖ ≤ Bd) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ →
    ∃ R N : ℕ,∃ C C1 α0 : ℝ,0 ≤ C ∧ 0 ≤ C1 ∧ 0<α0 ∧ ∀ (g : ι → ℝ → ℝ),
    (∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g i x-g i y| ≤ L*|x-y|) →
    (∀ i,∀ x ∈ Set.Icc (0:ℝ) 1,|g i x| ≤ G) →
    ∀ (A : ι → Bool → SlabWave → ℝ),(∀ i s k,A i (!s) (-k)=A i s k) → (∀ i s k,|A i s k| ≤ B) →
    ∀ n ≥ N,∀ M (_ : NeZero M) (S E2 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Sᵀ=S → E2ᵀ=E2 →
    ∀ {α β e2 : ℝ},0 ≤ α → α ≤ α0 → 0 ≤ β → 0 ≤ e2 →
    (∀ y,|bil (S-E2-quantSymC g A) y y| ≤ α*∑ x,y x^2+β*∑ x,faceWt σ (jSite x)*y x^2) →
    (∀ x y,|bil (S-E2-quantSymC g A) x y| ≤ (Eb/2)*(∑ z,x z^2+∑ z,y z^2)) →
    (∀ x y,|bil E2 x y| ≤ (e2/2)*(∑ z,x z^2+∑ z,y z^2)) →
    ∀ v,|bil (S*DT ν T) v v+bil (quantSymC g (fun i s k => A i s k*loss208 ν k)) v v| ≤
      (ζ+(Fintype.card ι:ℝ)*((B*(D*(1+T)^(-(1:ℝ)/6))/2)*(1+G^2))+(e2/2)*(1+Bd^2))*∑ x,v x^2+
        C*bil (faceBand R) v v+C1*β*∑ x,faceWt σ (jSite x)*v x^2 := by
  obtain ⟨D,hD,h1⟩ := ret_one (ι:=ι) hν hL hG0 hB hσ hEb0
  refine ⟨D,hD,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,C1,α0,hC,hC1,hα0,h⟩ := h1 hT hζ
  refine ⟨R,N,C,C1,α0,hC,hC1,hα0,?_⟩
  intro g hgL hG A hA hAB n hn M _ S E2 hS hE2 α β e2 hα hαα hβ he2 hQ hEb hE2b v
  have hS' : (S-E2)ᵀ=S-E2 := by rw [transpose_sub,hS,hE2]
  have k := h g hgL hG A hA hAB n hn M ‹_› (S-E2) hS' hα hαα hβ hQ hEb v
  have split : S*DT ν T=(S-E2)*DT ν T+E2*DT ν T := by rw [Matrix.sub_mul]; abel
  rw [split,bil_add,bil_mulRt E2]
  have k2 := hE2b v (DT (n:=n) (M:=M) ν T *ᵥ v)
  have k3 := DT_vec (n:=n) (M:=M) (ν:=ν) hBd0 (hBd T hT) v
  have hV : 0 ≤ ∑ x,v x^2 := sum_nonneg fun z _ => sq_nonneg _
  have : (e2/2)*(∑ z,v z^2+∑ z,(DT ν T *ᵥ v) z^2) ≤ (e2/2)*(1+Bd^2)*∑ x,v x^2 := by
    have := mul_le_mul_of_nonneg_left k3 (by positivity : (0:ℝ) ≤ e2/2); nlinarith
  have := abs_add_le (bil ((S-E2)*DT ν T) v v+bil (quantSymC g (fun i s k => A i s k*loss208 ν k)) v v)
    (bil E2 v (DT ν T *ᵥ v))
  rw [show bil ((S-E2)*DT ν T) v v+bil E2 v (DT ν T *ᵥ v)+bil (quantSymC g (fun i s k => A i s k*loss208 ν k)) v v=
    (bil ((S-E2)*DT ν T) v v+bil (quantSymC g (fun i s k => A i s k*loss208 ν k)) v v)+bil E2 v (DT ν T *ᵥ v) by ring]
  nlinarith

end
end SlabHeat3D
