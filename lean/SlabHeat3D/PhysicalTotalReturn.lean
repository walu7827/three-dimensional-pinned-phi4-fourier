import SlabHeat3D.ReturnWindowError
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {ν ℓ T B : ℝ}

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {ε : ℕ → ℝ}
  (p : 0<ν) (he : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
  (hl : 0<ℓ) {R : ℝ} (hr : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
  (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)
local notation "w" => wrappedWindow g
local notation "read" => (fun n s => boardRead (U n s) (C₀ n s) ν (ε n) B)

variable {α δ : ℝ}
local notation "input" => (fun n s (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput (U n s) (w n) (α*ε n^2) δ B η β l)

/-- Absolute remainder in (119). The arbitrary extension outside the
Hartree range is immaterial, as the next theorem supplies s eventually. -/
def middleReturnError (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) : ℝ :=
  if s : 3*ε n<ν^4 then
    ‖middleReading (α*ε n^2) (δ*n) (B*n) (faceCorrelationGap (U n s) ν (ε n))-
      prescribedBathGap p ℓ α δ B-
      (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,boardRead (U n s) (C₀ n s) ν (ε n) B
        (fun t => totalInput (U n s) (w n) (α*ε n^2) δ B t β l) η)‖
  else 0

include scale hr aspect hg in
/-- R13 (116) and (117) on the same board. The tolerance is taken after
fixing the list. The substitution cost comes from (107) alone and the
bounded prescribed transport. -/
theorem physical_total_return (ha : 0<α) (hd : 0<δ) (hB : δ≤B)
    {β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)}
    (h : ∀ a, TracksProduct (m:=m) p he hl g a (β a)) (l : List (FixedProduct (ℓ*B)))
    (r : ℝ) (rp : 0<r) :
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,0<n ∧ cMass (w n)=1 ∧
      (∀ η,ReturnProjection (U n s) (C₀ n s) (input n s β l η) (B*n) (η/n)) ∧
      Integrable (read n s (input n s β l)) ∧
      middleReturnError (m:=m) p he g α δ B β l n <
        ‖prescribedTest p ℓ α δ B-fixedSum l‖*weakCost p ℓ B+r := by
  have hb := hd.le.trans hB
  filter_upwards [face_weak_return p he scale hl hr aspect ha hd hB g hg _ (half_pos rp),
    fixed_return_sum p he hl g hb h l _ (half_pos rp)] with n f b
  obtain ⟨s,hn,hu,a,_,i,d⟩ := f
  refine ⟨s,hn,hu,fun η => total_input_projection (M:=m n) p (he n) s (w n) β
    (α*ε n^2) δ B η l,?_⟩
  have v := weak_substitution p hl B a (prescribedTest p ℓ α δ B) (fixedSum l)
  rw [prescribed_bath_cancel p hl ha hd hB] at v
  have e := window_error n ((ε n:ℂ)^2) (r:=r)
    (f:=fun η => faceAngularDensity n (α*ε n^2) δ B η *
      read n s (fun t => faceHessian (U n s) (t/n)) η)
    (k:=read n s (input n s β l)) i d v (b s hn hu)
      (total_input_read (M:=m n) p (he n) s (w n) β hn hb (α*ε n^2) δ l)
  refine ⟨e.1,?_⟩
  rw [middleReturnError,dif_pos s]
  have q := e.2
  rw [dist_eq_norm] at q
  exact q

end
end SlabHeat3D
