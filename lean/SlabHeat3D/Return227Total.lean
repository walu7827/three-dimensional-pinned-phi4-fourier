import SlabHeat3D.Return227Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable (hl : 0<ℓ) {α δ : ℝ}

local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l
local notation "W₀" => response210 (m:=m) p a g α δ B

include scale hd aspect hg hl in
/-- R24 §8. Restore b_n on the face and n/(n+1) β on each packet.
The bound remains integrable on all frequencies at fixed L and list. -/
theorem total227 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (L : ℕ) :
    Weighted227 (W₀ β l L) := by
  have hb := d.trans_le hB
  induction l with
  | nil =>
    let z : FixedProduct (ℓ*B) :=
      ⟨0,contDiff_const,by simp,⟨Empty,inferInstance,Empty.elim⟩⟩
    have x := single227 p a scale hd aspect g hg hl hb z L
      (fun n s η => faceHessian (W n s) (η/n)) (fun _ _ _ => Or.inl rfl)
    obtain ⟨C,cp,h⟩ := face_density_sequence ha d hB ε scale
    let w := fun η : ℝ => C*(1+‖η‖)^(-((3:ℕ):ℝ))
    have i : Integrable w := (integrable_one_add_norm (by norm_num) :
      Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul C
    apply (x.weight (w:=fun n η => faceAngularDensity n (α*ε n^2) δ B η) i ?_).congr
    · filter_upwards [fourth_boards p a scale] with n v η
      obtain ⟨s,hn⟩ := v
      obtain ⟨f,e⟩ := linear227 (M:=m n) p (a n) s hn hb.le η L
      simp only [retained227,response210,dif_pos s,totalInput,bulkSumInput,List.map_nil,
        List.sum_nil,smul_zero,add_zero,e,map_smul,smul_eq_mul]
    · exact Eventually.of_forall fun n η => by
        unfold w
        rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,←div_eq_mul_inv]
        exact (h n).2.2 η
  | cons u l ih =>
    have x := single227 p a scale hd aspect g hg hl hb u L
      (fun n s η => productInput (W n s) (wrappedWindow g n) B η u) (fun _ _ _ => Or.inr rfl)
    have w : ∀ᶠ n : ℕ in atTop,∀ η : ℝ,‖(n:ℂ)/(n+1)*β u η‖ ≤ 2*‖β u η‖ := by
      filter_upwards [ratio128.norm.eventually_lt_const (show ‖(1:ℂ)‖<2 by norm_num)] with n t η
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right t.le (norm_nonneg _)
    apply (ih.add (x.weight (w:=fun n η => (n:ℂ)/(n+1)*β u η)
      ((β u).integrable.norm.const_mul 2) w)).congr
    filter_upwards [fourth_boards p a scale] with n v η
    obtain ⟨s,hn⟩ := v
    obtain ⟨f,e⟩ := linear227 (M:=m n) p (a n) s hn hb.le η L
    have eq : F n (W n s) β (u::l) η=F n (W n s) β l η+
        ((n:ℂ)/(n+1)*β u η) • productInput (W n s) (wrappedWindow g n) B η u := by
      simp only [totalInput,bulkSumInput,List.map_cons,List.sum_cons,smul_add,mul_smul]
      abel
    dsimp only at eq
    simp only [retained227,response210,dif_pos s,eq,e,map_add,map_smul,smul_eq_mul]

include scale hd aspect hg hl in
/-- Remove W_L at every sufficiently large fixed L, and only then
use the signed limsup in R23 (210) to remove the full sixth pairing. -/
theorem sixth227 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (source190 (m:=m) p a g α δ B β l) := by
  obtain ⟨ia,bd,q⟩ := r23_210 p a scale hd aspect g hg hl ha d hB β inv l
  refine ⟨ia.exists.choose_spec.mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro r hr
  obtain ⟨L,h,b,t⟩ := (ia.and (bd.and (q.eventually_lt_const (half_pos hr)))).exists
  obtain ⟨⟨f,i,y⟩,z⟩ := total227 p a scale hd aspect g hg hl ha d hB β l L
  have v := integrate199 (f:=W₀ β l L) (e:=fun n η => ‖W₀ β l L n η‖)
    (h.mono fun _ w => w.2) (fun η => tendsto_zero_iff_norm_tendsto_zero.mp (z η)) i
    (y.mono fun _ k η => ⟨le_rfl,k η⟩)
  filter_upwards [h,eventually_lt_of_limsup_lt t b,
    (tendsto_zero_iff_norm_tendsto_zero.mp v.2).eventually_lt_const (half_pos hr)] with n u e w
  rw [dist_zero_right]
  rw [integral_sub u.1 u.2] at e
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add e w).trans_eq (add_halves r))

end
end SlabHeat3D.EulerSum
