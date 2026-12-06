import SlabHeat3D.ShortComparison
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n))
local notation "B" => (fun n => bareRoot ν n (m n))
local notation "J" => (fun n => SlabCoord (Site n (m n)))
/-- Apply the two-leg approximation to the periodic covariance actually
used in R5 (42). No covariance bound is left as a hypothesis. -/
theorem periodic_record_limit
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (l q : ℝ) {u : ℝ} (hu : 0≤u) :
    Tendsto (fun j => limsup (fun n =>
      ‖signedContraction (periodicTwoTime ν u) (nativeFace (U n) (l*ε n^2/q))-
        signedContraction (periodicTwoTime ν u)
          (chartProduct (B n) (slabQuantize (faceFejer ν ℓ l q j)))‖) atTop) atTop (𝓝 0) :=
  native_record_limit hν he hs scale hm l q
    (fun n => periodicTwoTime (n:=n) (M:=m n) ν u)
    (fun _ => periodic_two_time_bound hν hu)

end
end SlabHeat3D
