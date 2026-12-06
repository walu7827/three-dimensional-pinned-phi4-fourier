import SlabHeat3D.Top210Integral
import SlabHeat3D.Join199Physical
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
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}

variable (hl : 0<ℓ)
local notation "A₀" => source190 (m:=m) p a g α δ B
local notation "W₀" => response210 (m:=m) p a g α δ B

private theorem combine210 {A V Y T : ℝ → ℂ} {r : ℝ}
    (ia : Integrable A) (iv : Integrable V) (it : Integrable T)
    (ie : Integrable (fun η => V η-Y η-T η))
    (h : ‖∫ η,A η-V η‖<r/2)
    (e : ‖∫ η,V η-Y η-T η‖<r/2/2) (t : ‖∫ η,T η‖<r/2/2) :
    Integrable Y ∧ ‖∫ η,A η-Y η‖<r := by
  let E := fun η => V η-Y η-T η
  have w : Y=fun η => V η-(E η+T η) := by funext η; unfold E; abel
  have q : (fun η => A η-Y η)=fun η => (A η-V η)+(E η+T η) := by
    funext η
    unfold E
    ring
  refine ⟨w.symm ▸ (show Integrable (fun η => V η-(E η+T η)) from iv.sub (ie.add it)),?_⟩
  change ‖∫ η,(fun x => A x-Y x) η‖<r
  have i₁ : Integrable (fun η => A η-V η) := ia.sub iv
  have i₂ : Integrable (fun η => E η+T η) := ie.add it
  have i₃ : Integrable E := ie
  rw [q,integral_add i₁ i₂,integral_add i₃ it]
  exact (norm_add_le _ _).trans_lt ((add_lt_add h ((norm_add_le _ _).trans_lt
    (add_lt_add e t))).trans_eq (by ring))

include scale hd aspect hg hl in
/-- R23 (210) on the combined test. Retain the descent into layer L,
integrate with its sign, take the board limsup, then remove L. -/
theorem r23_210 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    (∀ᶠ L in atTop,∀ᶠ n in atTop,
      Integrable (A₀ β l n) ∧ Integrable (W₀ β l L n)) ∧
    (∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖∫ η,A₀ β l n η-W₀ β l L n η‖)) ∧
    Tendsto (fun L => limsup (fun n => ‖∫ η,A₀ β l n η-W₀ β l L n η‖) atTop)
      atTop (𝓝 0) := by
  let f := fun L n => ‖∫ η,A₀ β l n η-W₀ β l L n η‖
  obtain ⟨ia,bd,t⟩ := r22_200 p a scale hd aspect g hg hl ha d hB β inv l
  have u (r : ℝ) (hr : 0<r) : ∀ᶠ L in atTop,∀ᶠ n in atTop,
      Integrable (A₀ β l n) ∧ Integrable (W₀ β l L n) ∧ f L n<r := by
    have h := (tendsto_add_atTop_nat 2).eventually
      (ia.and (bd.and (t.eventually_lt_const (half_pos hr))))
    obtain ⟨k,hk⟩ := eventually_atTop.mp (h.and
      (top_small210 p a scale hd aspect g hg hl ha d hB β inv l (half_pos (half_pos hr))))
    filter_upwards [eventually_ge_atTop (k+1)] with L le
    obtain ⟨i,rfl⟩ : ∃ i,L=i+1 := ⟨L-1,by omega⟩
    obtain ⟨⟨ia',b,q⟩,z⟩ := hk i (by omega)
    have e := fixed210 p a scale hd aspect g hg hl ha d hB β inv l i
    filter_upwards [ia',eventually_lt_of_limsup_lt q b,z,e.1,
      (tendsto_zero_iff_norm_tendsto_zero.mp e.2).eventually_lt_const (half_pos (half_pos hr))]
      with n j v y m₀ w
    exact ⟨j.1,combine210 j.1 j.2 y.1 m₀ v w y.2⟩
  have b : ∀ᶠ L in atTop,IsBoundedUnder (· ≤ ·) atTop (f L) :=
    (u 1 zero_lt_one).mono fun _ t => isBoundedUnder_of_eventually_le (t.mono fun _ z => z.2.2.le)
  refine ⟨(u 1 zero_lt_one).mono fun _ t => t.mono fun _ z => ⟨z.1,z.2.1⟩,b,
    tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r hr
    filter_upwards [b] with L v
    apply hr.trans_le
    apply le_limsup_of_le v
    intro x hx
    obtain ⟨n,hn⟩ := hx.exists
    exact (norm_nonneg _).trans hn
  · intro r hr
    filter_upwards [u _ (half_pos hr)] with L v
    have z : ∀ᶠ n in atTop,0≤f L n := Eventually.of_forall fun _ => norm_nonneg _
    exact (limsup_le_of_le (isBoundedUnder_of_eventually_ge z).isCoboundedUnder_le
      (v.mono fun _ y => y.2.2.le)).trans_lt (half_lt_self hr)

end
end SlabHeat3D.EulerSum
