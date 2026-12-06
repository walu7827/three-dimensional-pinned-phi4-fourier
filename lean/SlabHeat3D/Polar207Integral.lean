import SlabHeat3D.Polar207Physical
import SlabHeat3D.Polar207Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)
variable (hl : 0<ℓ)

include scale hd aspect hg hl in
/-- Sum every leg at fixed layer and restore ε^(j+1) before integrating.
The majorant never uses the frequency-dependent second bound of (201). -/
theorem correction_fades207 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    Fades128 (fun n η => if s : 3*ε n<ν^4 then
      correction207 p (a n) s B η (x₀ n s β l η) j else 0) := by
  have hb := d.trans_le hB
  obtain ⟨b,ib,_,L,lp,q⟩ := r23_201_total p a scale hd aspect g hg ha d hB β l j
  obtain ⟨H,hp,v⟩ := board190_scale a scale
  obtain ⟨K,kp,w⟩ := local_norm207 p a scale hd aspect hb
  let A := H^(j+1)*((layerPred j+3:ℕ):ℝ)
  have ap : 0≤A := by have := zero_le_one.trans hp; unfold A; positivity
  let f := fun n η => if s : 3*ε n<ν^4 then correction207 p (a n) s B η (x₀ n s β l η) j else 0
  apply integrate199 (f:=f) (e:=fun n η => ‖f n η‖) _ _
    (((ib.const_mul K).const_mul L).const_mul A)
  · filter_upwards [q,v,w,eventually_gt_atTop 0] with n h t r hn η
    obtain ⟨s,y⟩ := h
    simp only [f,dif_pos s]
    refine ⟨le_rfl,correction_bound207 p (a n) s hn hb.le η _ j t (fun i => ?_)⟩
    exact ((y η).1 _).1.trans (mul_le_mul_of_nonneg_left
      ((leg_size202 _ i _).trans (mul_le_mul (r s) (y η).2.1 (layer_size_nonneg _) kp)) lp)
  · filter_upwards [fourth_boards p a scale] with n h
    obtain ⟨s,hn⟩ := h
    simp only [f,dif_pos s]
    exact correction_integrable207 p (a n) s hn hb.le (fun η => x₀ n s β l η)
      (input199 p a g hl ha d hB β inv l s hn) j
  · intro η
    apply tendsto_order.2
    refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (norm_nonneg _),?_⟩
    intro r hr
    let e := r/(A+1)
    have ep : 0<e := by unfold e; positivity
    have z : A*e<r := by
      have u : e*(A+1)=r := div_mul_cancel₀ _ (by positivity)
      linarith only [ep,u]
    filter_upwards [q,v,eventually_gt_atTop 0,point207 p a scale hd aspect hb η (b η) lp ep]
      with n h t hn small
    obtain ⟨s,y⟩ := h
    simp only [f,dif_pos s]
    exact (correction_bound207 p (a n) s hn hb.le η _ j t
      (fun i => (small s _ i _ (y η).1 (y η).2).2.le)).trans_lt z

end
end SlabHeat3D.EulerSum
