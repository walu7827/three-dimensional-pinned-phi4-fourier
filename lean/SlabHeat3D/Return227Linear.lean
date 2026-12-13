import SlabHeat3D.Top210Physical
import SlabHeat3D.Decay226Source
import SlabHeat3D.Poly211Weights
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open private step200 from SlabHeat3D.Tail200Linear
variable {n M : ℕ} [NeZero M] {ν ε B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "Q" => J → J → ℂ

/-- R24 §8. At a fixed frequency the entire retained sum is linear in
the Hessian, before applying either of the two outside time weights. -/
theorem linear227 (hn : 0<n) (hb : 0≤B) (η : ℝ) (L : ℕ) :
    ∃ f : (Q) →ₗ[ℂ] ℂ, ∀ x : Q,paper210 p a s B L η (halfSlots x)=f x := by
  let H : (Q) →ₗ[ℂ] ComplexSlots J 2 :=
    { toFun := halfSlots
      map_add' := by intro x y; funext v; simp [halfSlots,mul_add]
      map_smul' := by intro c x; funext v; simp [halfSlots]; ring }
  have ht := mul_nonneg hb (Nat.cast_nonneg n)
  have h₁ (i : ℕ) : ∃ f : ComplexSlots J 2 →ₗ[ℂ] ℂ,∀ x,mean210 p a s B η x i=f x := by
    obtain ⟨y,hy⟩ := layer200_linear U R₀ (η/n) (i+1)
    have hw : MemLp (portPhase (η/n)) 2 (volume.restrict (Icc 0 (R₀ (i+1)))) := by
      simpa only [one_mul] using weighted_cont_mem (R:=R₀ (i+1)) (memLp_const (1:ℂ)) (phase_cont (η/n))
    let x := (complexRaiseMap U⁻¹).comp y
    let z := ((R₀ (i+1):ℂ)⁻¹) • ((step200 U hw).comp x)
    refine ⟨(ε:ℂ)^i • ((grade200 p a s hn ht (η/n)).comp z),fun t => ?_⟩
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,z,x,hy,smul_eq_mul]
    rfl
  have h₂ (j : ℕ) : ∃ f : ComplexSlots J 2 →ₗ[ℂ] ℂ,∀ x,diagonal210 p a s B η x j=f x := by
    obtain ⟨y,hy⟩ := layer200_linear U R₀ (η/n) (j+1)
    let z := (slotsMap203 (D206 ν)).comp y
    refine ⟨(ε:ℂ)^(j+1) • ((grade200 p a s hn ht (η/n)).comp z),fun t => ?_⟩
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,z,hy,smul_eq_mul]
    rfl
  choose f hf using h₁
  choose u hu using h₂
  refine ⟨((∑ i ∈ range (L-1),f i)+(∑ j ∈ range L,u j)).comp H,fun x => ?_⟩
  simp only [paper210,hf,hu,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sum_apply]
  rfl

end
end SlabHeat3D.EulerSum
