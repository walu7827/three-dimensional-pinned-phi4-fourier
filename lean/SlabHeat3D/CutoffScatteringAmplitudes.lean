import SlabHeat3D.CutoffReflectedResolvent
import SlabHeat3D.CentralWronskian
import SlabHeat3D.NormalCharacteristicRoot
namespace SlabHeat3D
open Matrix Complex Finset
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "L" => Fin (n+1)
local notation "S" => Site n M

def layerContrast (ε c : ℝ) (v : L → ℝ) (r : ℕ) : ℂ :=
  if h : r≤n then ((3*ε*(v ⟨r,Nat.lt_succ_of_le h⟩-c):ℝ):ℂ) else 0

theorem bulk_coefficient_difference (ν ε c : ℝ) (v : L → ℝ) (k : Face M) (z ρ : ℂ)
    (disp : ρ+ρ⁻¹=2+(normalBackground ν ε c k:ℂ)+z^2) {r : ℕ} (hr : r≤n) :
    normalCoefficient ν ε v k z r-(ρ+ρ⁻¹)=layerContrast ε c v r := by
  rw [disp]; simp only [normalCoefficient,layerContrast,dif_pos hr,normalBackground,transverse_symbol_cosine]
  push_cast; ring

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)
local notation "c₀" => periodicHartreeValue hν hg hε n M hs
local notation "v₀" => hartreeProfile n M hν hg hε hs
local notation "vᵣ" => cutoffLayers n M hν hg hε hs (n/5)

theorem physical_cutoff_decaying_root (k : Face M) {z : ℂ} (hz : 0<z.re) :
    ∃! ρ : ℂ,ρ≠0 ∧ ‖ρ‖<1 ∧ ρ+ρ⁻¹=2+(normalBackground ν ε c₀ k:ℂ)+z^2 :=
  unique_decaying_root (normal_background_nonneg hε (physical_periodic_hartree_value hν hg hε n M hs).1.le k) hz

/-- Physical (30) at the first layer after the left potential. All coefficients in
the two sums use the original open-slab fixed point and same-size torus reference. -/
theorem physical_left_reflection_amplitudes (k : Face M) (z ρ : ℂ) (hρ : ρ≠0)
    (disp : ρ+ρ⁻¹=2+(normalBackground ν ε c₀ k:ℂ)+z^2) :
    let R := n/5
    let u := leftTransfer (normalCoefficient ν ε vᵣ k z) (1-z)
    let v := layerContrast ε c₀ (fun l : L => v₀ (l,0))
    reflectionA ρ u (R+1)=1-(1-z)*ρ+∑ r ∈ range (R+1),v r*u (r+1)*ρ^(r+1) ∧
    reflectionB ρ u (R+1)=(1-z)*ρ-ρ^2-∑ r ∈ range (R+1),v r*u (r+1)*ρ*(ρ⁻¹)^r := by
  intro R u v
  let a := normalCoefficient ν ε vᵣ k z
  have diff (r : ℕ) (hr : r∈range (R+1)) : a r-(ρ+ρ⁻¹)=v r := by
    have b := mem_range.mp hr
    have rr : r≤n/5 := by change r<n/5+1 at b; omega
    have rn : r≤n := by omega
    rw [bulk_coefficient_difference ν ε c₀ vᵣ k z ρ disp rn]
    let l : L := ⟨r,Nat.lt_succ_of_le rn⟩
    have dep : endDepth l≤n/5 := (min_le_left r (n-r)).trans rr
    dsimp only [v]; simp only [layerContrast,dif_pos rn]
    change ((3*ε*(cutoffProfile (n/5) v₀ c₀ (l,(0:Face M))-c₀):ℝ):ℂ)=_
    rw [cutoffProfile,if_pos dep]
  have ⟨A,B⟩ := finite_reflection_amplitudes a (1-z) ρ hρ (R+1)
  refine ⟨A.trans ?_,B.trans ?_⟩
  · congr 1; apply sum_congr rfl; intro r hr; dsimp only; rw [diff r hr]
  · congr 1; apply sum_congr rfl; intro r hr; dsimp only; rw [diff r hr]

theorem physical_wronskian_identity (hn : 0<n) (k : Face M) (z : ℂ)
    (ρ : ℂ) (hρ : ρ≠0) (disp : ρ+ρ⁻¹=2+(normalBackground ν ε c₀ k:ℂ)+z^2) :
    let R := n/5
    let a := normalCoefficient ν ε vᵣ k z
    let u := leftTransfer a (1-z)
    let A := reflectionA ρ u (R+1)
    let B := reflectionB ρ u (R+1)
    transferDenominator a (1-z) n*(ρ*(1-ρ^2))=A^2*(ρ⁻¹)^n-B^2*ρ^n := by
  intro R a u A B
  have flat {s : ℕ} (lower : R+1≤s) (upper : s≤n-R) :
      reflectionA ρ u s=A ∧ reflectionB ρ u s=B := by
    apply amplitudes_constant_between a (1-z) ρ hρ lower
    intro r h1 h2
    have rn : r≤n := by omega
    let l : L := ⟨r,Nat.lt_succ_of_le rn⟩
    have deep : ¬endDepth l≤R := by change ¬min r (n-r)≤R; omega
    have eq := bulk_coefficient_difference ν ε c₀ vᵣ k z ρ disp rn
    have nc : layerContrast ε c₀ vᵣ r=0 := by
      rw [layerContrast,dif_pos rn]; change ((3*ε*(cutoffProfile R v₀ c₀ (l,(0:Face M))-c₀):ℝ):ℂ)=0
      rw [cutoffProfile,if_neg deep]; simp
    exact sub_eq_zero.mp (eq.trans nc)
  have hm : ∀ l : L,vᵣ l.rev=vᵣ l := physical_cutoff_layers_mirror hν hg hε hs (n/5)
  have eq := transfer_wronskian_amplitudes a (1-z) ρ hρ (k:=n/2) (by omega : n/2≤n)
    (fun _ h => normal_coefficient_mirror ν ε vᵣ hm k z h)
  obtain ⟨lA,lB⟩ := flat (s:=n/2+1) (by dsimp only [R]; omega) (by dsimp only [R]; omega)
  obtain ⟨rA,rB⟩ := flat (s:=n-n/2) (by dsimp only [R]; omega) (by dsimp only [R]; omega)
  change transferDenominator a (1-z) n*(ρ*(1-ρ^2))=
    reflectionA ρ u (n/2+1)*reflectionA ρ u (n-n/2)*(ρ⁻¹)^n-
    reflectionB ρ u (n/2+1)*reflectionB ρ u (n-n/2)*ρ^n at eq
  rw [lA,rA,lB,rB,←sq,←sq] at eq
  exact eq

/-- The central Wronskian of the two physical mirrors, including the static
small layer cases n=1,...,4. No quantitative bound on its size is asserted. -/
theorem physical_central_wronskian (hn : 0<n) (k : Face M) {z : ℂ} (hz : 0<z.re)
    (ρ : ℂ) (hρ : ρ≠0) (decay : ‖ρ‖<1) (disp : ρ+ρ⁻¹=2+(normalBackground ν ε c₀ k:ℂ)+z^2) :
    let R := n/5
    let a := normalCoefficient ν ε vᵣ k z
    let u := leftTransfer a (1-z)
    let A := reflectionA ρ u (R+1)
    let B := reflectionB ρ u (R+1)
    A^2*(ρ⁻¹)^n-B^2*ρ^n≠0 ∧
      transferDenominator a (1-z) n=(A^2*(ρ⁻¹)^n-B^2*ρ^n)/(ρ*(1-ρ^2)) := by
  intro R a u A B
  have eq := physical_wronskian_identity hν hε hs hn k z ρ hρ disp
  have den := mul_ne_zero hρ (decaying_root_off_threshold decay)
  have d := (physical_cutoff_reflected_resolvent (n:=n) hν hε hs (n/5) hz k 0 0).2.1
  exact ⟨eq ▸ mul_ne_zero d den,(eq_div_iff den).mpr eq⟩

end
end SlabHeat3D
