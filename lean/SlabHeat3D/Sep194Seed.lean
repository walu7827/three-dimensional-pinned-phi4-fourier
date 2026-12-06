import SlabHeat3D.Sep194Average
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

local notation "Iₙ" => fun n => Site n (m n)
local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

include scale hd aspect hg in
/-- The zero-delay estimate in (193) before restricting the open normal
coordinate. Its two row permutations can therefore include the finite
translations used by both approximating matrices in (194). -/
theorem seed194 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let K := K₀ n s β l η j
        layerSize K≤b η ∧
        ∀ e : MarkLayout (layerPred j+3) (layerPred j+1),
          ∀ (u v : Equiv.Perm (Iₙ n)) (i c : Bool),
            size193 ![u,v] (W n s) 0 e ![i,c] K≤(Real.sqrt n)⁻¹*b η := by
  obtain ⟨q,iq,qp,layer⟩ := frequency195 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨w,i,wp,bound⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  let N : ℝ := Fintype.card (Path191 (j+1))
  let f := cost193 ν C B (j+1)
  have fp : 0≤f := cost193_nonneg cp _ _ _
  have np : 0≤N := by unfold N; positivity
  refine ⟨fun η => q η+N*(f*(Real.sqrt 2*(w η/2))),
    iq.add ((((i.div_const 2).const_mul _).const_mul _).const_mul _),fun η => ?_,?_⟩
  · have := wp η
    have := qp η
    positivity
  filter_upwards [layer,size,aspect,bound,growing_coupling_small ep H,eventually_gt_atTop 0]
    with n h z ar g₀ small hn
  obtain ⟨s,hq⟩ := h
  refine ⟨s,fun η => ⟨(hq η).1.trans (le_add_of_nonneg_right ?_),?_⟩⟩
  · have := wp η
    positivity
  intro e u v b c
  have dec := fun r (hr : r ∈ Icc (0:ℝ) ((B+1)*n)) =>
    decay n (m n) ar _ (a n) (small _ z) s r hr.1 hr.2
  let x := halfSlots (F n (W n s) β l η)
  have xx : layerSize x≤Real.sqrt 2*(w η/2) := by
    have t := input_pair_scale (g₀ s η) (1/2)
    rw [show ‖(1/2:ℂ)‖*w η=w η/2 by norm_num; ring] at t
    have := wp η
    exact quadratic_matrix_size _ (by positivity) (input_row_mass (by positivity) t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (qp η))
    (inv_nonneg.mpr (Real.sqrt_nonneg n)))
  rw [mul_left_comm _ N]
  apply reassemble194
  intro t e'
  rw [le_inv_mul_iff₀ (Real.sqrt_pos_of_pos (by positivity : 0<(n:ℝ)))]
  have r := (labelled193 p (a n) s hn (d.trans_le hB) cp dec (η/n) x ![u,v] ![b,c]
    (j+1) (Nat.succ_pos _) t e' 0 le_rfl (by rw [add_zero]; exact elapsed193_le (d.trans_le hB) n _)).1
  exact (by simpa only [delay193,add_zero,Real.one_rpow,mul_one] using r :
    _≤f*layerSize x).trans (mul_le_mul_of_nonneg_left xx fp)

end
end SlabHeat3D.EulerSum
