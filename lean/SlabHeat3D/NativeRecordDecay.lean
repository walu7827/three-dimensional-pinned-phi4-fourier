import SlabHeat3D.RecordDecayBound
import SlabHeat3D.SlabPositionDecay
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
theorem native_position_bracket (P : Mat) (u : ℝ) (i j : I) :
    recordBracket (nativeTwoTime U K⁻¹ u) P false false (i,j)=
      ((hartreeState U U⁻¹ u (K⁻¹.col j,0)).1 i:ℂ) := by
  have a : (nativeColumn (Sum.inl j)).1=Pi.single j 1 := by
    funext k
    simp [nativeColumn,Pi.single_apply]
  have b : (nativeColumn (Sum.inl j)).2=0 := by
    funext k
    simp [nativeColumn,Pi.single_apply]
  simp [recordBracket,pairSlice,energyIndex,nativeTwoTime,energyChart,a,b]

private theorem decay_algebra {c f d u : ℝ} (hc : 0≤c)
    (hd : 0≤d) (hu : 0≤u) :
    let x := (1+u)^(-(7/6):ℝ)
    let y := (1+u)^(-(7/3):ℝ)
    let a := 6*(c*c*(d*(f*c*f)))
    let b := 18*((c*f)*(f*c)*(d*d))
    6*(c*c*(d*x*(f*c*f)))+18*((c*f)*(f*c)*(d*x*(d*x)))≤
      (1+a+b)*(x+y) := by
  have e : (1+u)^(-(7/3):ℝ)=((1+u)^(-(7/6):ℝ))^2 := by
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  dsimp only
  rw [e]
  apply sub_nonneg.mp
  generalize hx : (1+u)^(-(7/6):ℝ)=x
  have p : 0≤x := hx ▸ (by positivity : 0≤(1+u)^(-(7/6):ℝ))
  ring_nf
  positivity

/-- R5 (41), uniform in the entire real record frequency and both
board dimensions under precisely the aspect and smallness bounds of
the position decay estimate (26). -/
theorem native_record_decay {ν b A : ℝ} (p : 0<ν) (hb : 0≤b) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (s : 3*ε<ν^4) (ξ u : ℝ), 0≤u → u≤b*n →
      let W := hartreeEnergyRoot n M p oneSpring hε s
      let H := physicalHartree n M p oneSpring hε s
      ‖signedContraction (nativeTwoTime W H⁻¹ u) (nativeFace W ξ)‖≤
        C*((1+u)^(-(7/6):ℝ)+(1+u)^(-(7/3):ℝ)) := by
  obtain ⟨E,d,hE,hE',hd,h⟩ := slab_covariance_decay p hb ha
  let c := (1+1/ν)^2
  let f := forwardCost ν 1*(1/2)*forwardCost ν 1
  have pc : 0≤c := sq_nonneg _
  have pf : 0≤f := by unfold f forwardCost; positivity
  refine ⟨E,1+6*(c*c*(d*(f*c*f)))+18*((c*f)*(f*c)*(d*d)),hE,hE',by positivity,?_⟩
  intro n M inst aspect ε hε e s ξ u hu le W H
  refine (record_decay_bound _ _ pc pf (by positivity : 0≤d*(1+u)^(-(7/6):ℝ))
    (native_two_time_bound p hε s hu) (native_face_bound p hε s ξ) ?_).trans
    (decay_algebra pc hd.le hu)
  rintro ⟨i,j⟩
  rw [native_position_bracket,Complex.norm_real,Real.norm_eq_abs]
  exact h n M aspect ε hε e s u hu le j i

end
end SlabHeat3D
