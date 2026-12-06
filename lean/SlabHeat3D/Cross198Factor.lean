import SlabHeat3D.Cross198Derivative
import SlabHeat3D.Cross198Row
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "X" => ComplexSlots J 6

/-- Apply the actual square-root factorial weights to both sides.
The output average contributes 4, the untouched matching gives 3!,
and division by 4! leaves the choice of three of the six inputs. -/
theorem factor198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a) :
    (fun a : Fin 4 → J => ∑ d,(derivative198 p hg he hs a d:ℂ)*factorialInput K d)=
      factorialInput ((-120*(ε:ℂ)) • return197 U false (Equiv.refl _) K) := by
  let Z := send197 U false (triple197 U (Equiv.refl _) K)
  let c := (ε:ℂ)*(Real.sqrt ((6:ℕ).factorial:ℝ):ℂ)/(gramScale 4 6:ℂ)
  let F := fun a : Fin 4 → J => ∑ d,(derivative198 p hg he hs a d:ℂ)*factorialInput K d
  have f : symSlots F=F := sym_slots_fixed (fun σ => by
    funext a; simp only [F,Function.comp_apply,derivative_perm198])
  have e : F=c • ∑ s : Pick198 1,∑ _t : Pick198 3,
      ((-6:ℂ)*6) • (Z ∘ slotPerm (out198 s)) := by
    funext a
    simp only [F,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,Z]
    rw [←selected_sum198 p hg he hs K hk,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [derivative_four198,factorialInput,Complex.ofReal_div,Complex.ofReal_mul]
    unfold c
    ring
  change F=_
  rw [←f,e,sym_slots_smul,sym_slots_sum]
  simp_rw [sym_slots_sum,sym_slots_smul,sym_slots_permute,sum_const,card_univ]
  have a : Fintype.card (Pick198 1)=4 := by simp [Pick198]
  have b : Fintype.card (Pick198 3)=20 := by simp [Pick198]; decide
  rw [a,b]
  funext x
  change (c • (4 • (20 • (((-6:ℂ)*6) • symSlots Z)))) x=
    (Real.sqrt ((4:ℕ).factorial:ℝ):ℂ)*((-120*(ε:ℂ))*symSlots Z x)
  rw [←Nat.cast_smul_eq_nsmul ℂ (4:ℕ),←Nat.cast_smul_eq_nsmul ℂ (20:ℕ)]
  simp only [Pi.smul_apply,smul_eq_mul]
  have nz : (Real.sqrt ((6:ℕ).factorial:ℝ):ℂ)≠0 := by exact_mod_cast
    (Real.sqrt_pos_of_pos (by positivity : 0<((6:ℕ).factorial:ℝ))).ne'
  have az : (Real.sqrt ((4:ℕ).factorial:ℝ):ℂ)≠0 := by exact_mod_cast
    (Real.sqrt_pos_of_pos (by positivity : 0<((4:ℕ).factorial:ℝ))).ne'
  have sq : (Real.sqrt ((4:ℕ).factorial:ℝ):ℂ)^2=24 := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0≤((4:ℕ).factorial:ℝ))).trans
      (by norm_num [Nat.factorial] : ((4:ℕ).factorial:ℝ)=24)
  unfold c gramScale
  rw [Complex.ofReal_mul]
  field_simp
  linear_combination 120*(ε:ℂ)*symSlots Z x*sq

end
end SlabHeat3D.EulerSum
