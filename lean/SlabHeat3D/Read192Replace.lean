import SlabHeat3D.Read192StackBound
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "Rows" => Matrix S J ℝ
variable (sh : Fin 2 → Equiv.Perm (Site n M)) {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {f : Fin (k+1)} {z : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr f)).val<3)
    (hz : z.val<3) (zm : z≠e (.inl r)) (zf : z≠e (.inr f))

private theorem stack_split192 (B : Mat) (X : ComplexSlots J (k+1)) (A F : Mat) (D L : Rows) :
    mixedStack192 sh B e r f z X A D=
      mixedStack192 sh B e r f z X F L+
      (mixedStack192 sh B e r f z X (A-F) D+mixedStack192 sh B e r f z X F (D-L)) := by
  funext v
  simp only [mixedStack192,stackedRead,Pi.add_apply,Matrix.sub_apply,Complex.ofReal_sub,
    sub_mul,sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

include hm hf hz zm zf in
private theorem replace_bound192 {t η : ℝ} (ht : 0≤t) (hp : 0≤η) (c : Fin 2 → Bool)
    (X : ComplexSlots J (k+1)) (F : Mat) (L : Rows)
    (b : ‖F‖≤readingScale ν ^ 2+1)
    (h : ArrayOperatorBound (fun i j => newLegEntry U t (c r) i j-F i j) η)
    (g : ArrayOperatorBound (fun j x => readingRowAt U t (c (r.succAbove 0)) j x-L j x) η) :
    cLength (read193 sh U 0 e c (propagateSlots U t (rawRise U⁻¹ X)))≤
      cLength (mixedStack192 sh U e r f z X F L)+
      (readingScale ν ^ 2*(readingScale ν+readingScale ν ^ 2+1)*η)*cLength X := by
  let A := freshMatrix192 U t (c r)
  let D := rowMatrix192 U t (c (r.succAbove 0))
  have cp := (reading_scale_pos ν).le
  have x := stack_length192 p a s sh hm hf hz zm zf hp cp X (F:=A-F) (L:=D) h
    (timed_analysis p zero_le_one a s ht _)
  have y := stack_length192 p a s sh hm hf hz zm zf (by positivity : 0≤readingScale ν ^ 2+1)
    hp X (F:=F) (L:=D-L) (array192 b) g
  refine (rise_stack192 p a s sh hm hf hz zm zf ht c X).trans ?_
  rw [stack_split192 sh U X A F D L]
  refine (coeff_add _ _).trans (add_le_add le_rfl ((coeff_add _ _).trans ?_))
  exact (add_le_add x y).trans_eq (by ring)

/-- R22 (192), before the finite displacement sum. For any prescribed
error, the same radius works for all plates and all shifted readings.
Only the local term still needs the preceding layer estimate. -/
theorem replace_rise192 {t δ : ℝ} (ht : 0≤t) (hd : 0<δ) :
    ∃ R : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      {k : ℕ} (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (c : Fin 2 → Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ (F : Matrix (Site n M) (Site n M) ℝ)
        (L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ),
        range192 R F ∧ near192 id site192 R L ∧
        ‖F‖≤readingScale ν ^ 2+1 ∧ ‖L‖≤readingScale ν*forwardCost ν 1+1 ∧
        ∀ (sh : Fin 2 → Equiv.Perm (Site n M)) (X : ComplexSlots (SlabCoord (Site n M)) (k+1))
          (f : Fin (k+1)) (z : Fin (k+3)),
          (e (.inl r)).val<3 → (e (.inr f)).val<3 → z.val<3 →
          z≠e (.inl r) → z≠e (.inr f) →
          cLength (read193 sh B 0 e c (propagateSlots B t (rawRise B⁻¹ X)))≤
            cLength (mixedStack192 sh B e r f z X F (oldRow192 B L))+δ*cLength X := by
  let C := readingScale ν ^ 2*(readingScale ν+readingScale ν ^ 2+1)
  have cp : 0<C := by
    have h := reading_scale_pos ν
    unfold C
    positivity
  obtain ⟨R,h⟩ := mixed_rows192 p ht (div_pos hd cp)
  refine ⟨R,?_⟩
  intro n M _ ε a s k e r c
  obtain ⟨F,L,hf,hl,b,d,u,v⟩ := h n M a s (c r) (c (r.succAbove 0))
  refine ⟨F,L,hf,hl,b,d,?_⟩
  intro sh X f z hm hw hz zm zf
  have q := replace_bound192 p a s sh hm hw hz zm zf ht (div_pos hd cp).le c X F
    (oldRow192 (hartreeEnergyRoot n M p zero_le_one a s) L) b u v
  have eq : C*(δ/C)=δ := by field_simp
  rw [show readingScale ν ^ 2*(readingScale ν+readingScale ν ^ 2+1)=C from rfl,eq] at q
  exact q

end
end SlabHeat3D.EulerSum
