import SlabHeat3D.Return197Order
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord S
local notation "Mat" => Matrix S S ℝ

def mult197 (k : ℕ) := ((k+3:ℕ):ℂ)*((k+2:ℕ):ℂ)*((k+1:ℕ):ℂ)

theorem weight_six197 (k : ℕ) :
    mult197 k * permWeight197 k * ((newest197 k).card:ℂ)=6 := by
  have eq : (k+3).factorial=(k+3)*(k+2)*(k+1)*k.factorial := by
    rw [Nat.factorial_succ (k+2),Nat.factorial_succ (k+1),Nat.factorial_succ k]
    ring
  have nz : ((k+3).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [newest_count197,permWeight197,mult197,Complex.ofReal_inv,Complex.ofReal_natCast,
    Nat.cast_mul,←div_eq_mul_inv,div_mul_eq_mul_div,div_eq_iff nz,eq]
  push_cast
  ring

/-- The same multiplicity occurs in (195) and as 6 choose(6,3)
in the projection of (198). Only the sign and returning row differ. -/
theorem kept_six197 {ι : Type} [Fintype ι] (B : Mat) (b : Bool)
    (Y : ι → ComplexSlots J (k+3)) :
    mult197 k • kept197 B b Y=
      (6:ℂ) • ∑ t,return197 B b (Equiv.refl _) (Y t) := by
  have each (t : ι) :
      (∑ σ ∈ newest197 k,return197 B b σ (Y t))=
        ((newest197 k).card:ℂ) • return197 B b (Equiv.refl _) (Y t) := by
    rw [Nat.cast_smul_eq_nsmul,←sum_const]
    apply sum_congr rfl
    intro σ h
    rw [newest_blocks197] at h
    obtain ⟨g,_,rfl⟩ := mem_image.mp h
    exact block_return197 B b g (Y t)
  unfold kept197
  simp_rw [each]
  rw [←Finset.smul_sum,smul_smul,smul_smul,weight_six197]

end
end SlabHeat3D.EulerSum
