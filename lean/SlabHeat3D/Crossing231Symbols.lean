import SlabHeat3D.Crossing231Storage
import SlabHeat3D.Crossing231Speed
import SlabHeat3D.Crossing231Current
import SlabHeat3D.Crossing232Volume
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
open scoped ComplexConjugate SchwartzMap FourierTransform
variable {ν ℓ r : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hr : 0<r)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hg1 : (∫ u,‖g u‖^2)=1)
local notation "U" => fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n)
local notation "z" => fun n q s => frameLabel n (m n) q s

include hm scale hg hg1 in
theorem symbols231 (s : Bool) :
    ∀ᵐ x ∂frameLaw,
    Tendsto (fun n => diagonal231 (storageMat229 (U n)) (wrappedWindow g n) (z n x s))
      atTop (𝓝 (polar231 storage231 (framePoint x) s)) ∧
    Tendsto (fun n => diagonal231 (currentMat229 (U n)) (wrappedWindow g n) (z n x s))
      atTop (𝓝 (polar231 (current231 ν) (framePoint x) s)) := by
  filter_upwards [frame_grid_limit hm,frame_nongrazing] with q i k
  rcases q with ⟨w,X,y,b⟩
  obtain ⟨k,e,_⟩ := k
  change (k:WaveCircle)=w at e
  subst w
  let p := fun n => cellFace (m n) ((k:WaveCircle),X,y,b)
  have h := storage_symbol231 hν he hs scale p i.2.2.1 i.2.2.2 g hg s k hg1 i.1 i.2.1
  refine ⟨h,?_⟩
  have t := current_wave231 hν he hs scale p i.2.2.1 i.2.2.2 g hg s k hg1 i.1 i.2.1
  have a := (Complex.continuous_re.continuousAt.tendsto.comp t).ofReal.const_mul 2
  simp only [Function.comp_apply] at a
  rw [speed231] at a
  simp only [diagonal231,flux_diag231]
  exact a

end
end SlabHeat3D
