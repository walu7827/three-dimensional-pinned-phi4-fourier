import SlabHeat3D.Seed215Action
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- The initial two-leg estimate needed by R24 (215) and (217).
The constant is chosen before the board, frequency, last weight and delay. -/
theorem seed_reads215 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ : RealPoly211) :
    ∃ A : ℝ,0≤A ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ h : ℝ,0≤h → h≤B*n → reads215 (W n s) h (start214 (l:=l) y) (A*delay193 h) := by
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤2*B+1 by linarith) hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨L,lp,op⟩ := fixed_bound211 (m:=m) p a scale P₀ Q₀
  obtain ⟨_,_,w,wp,ws,weight⟩ := physical215 p P₀ Q₀ 0
  let F := parityPolynomial u.poly
  obtain ⟨G,k⟩ := packet_symbol_bounded F.continuous
  let r := max (1/2:ℝ) (B*|G|)
  have rp : 0≤r := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left ..)
  let A := (Fintype.card (Path191 (l+1)):ℝ)*(cost193 ν C B (l+1)*(Real.sqrt 2*(r/2)))
  let L₀ := max L (2*∑' v,w v)
  have cp' := cost193_nonneg cp ν B (l+1)
  have ap : 0≤A := by unfold A; positivity
  refine ⟨max A (((layerPred l+3:ℕ):ℝ)*(L₀*A)),ap.trans (le_max_left ..),?_⟩
  filter_upwards [op,wrapped_unit g hg,eventually_gt_atTop 0,aspect,size,
    growing_coupling_small ep H] with n o unit hn ar b sm
  intro s η f hf x hx y hy h hp win
  have pair : PairBound f r := by
    rcases hf with rfl|rfl
    · exact matrix_pair_mono (face_hessian_bound p zero_le_one (a n) s (η/n)) (le_max_left ..)
    · exact matrix_pair_mono (bulk_hessian_bound p zero_le_one (a n) hn s hb.le (abs_nonneg G)
        (packet_hessian_bound unit F.continuous (abs_nonneg G)
          (fun y hy => (k y hy).trans (le_abs_self G))) (η/n)) (le_max_right ..)
  have dp := (delay193_pos hp).le
  have q : reads215 (W n s) h x (A*delay193 h) := by
    intro j e σ c
    refine (history_marks215 p (a n) s hn hb cp
      (fun t ht => decay n (m n) ar _ (a n) (sm _ b) s t ht.1 ht.2)
      (η/n) (halfSlots f) l h hp win x hx e σ c).trans ?_
    unfold A
    rw [←mul_assoc (Fintype.card (Path191 (l+1)):ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pair_size201 rp pair) cp') (by positivity)) dp
  intro j e σ c
  rcases hy with hy|hy <;> subst y
  · exact (start_read215 (l:=l) (W n s) x q e σ c).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dp)
  have v : reads215 (W n s) h (slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ))
      (((layerPred l+3:ℕ):ℝ)*(L₀*(A*delay193 h))) :=
    slots_marks215 p (a n) s P₀ Q₀ hn w wp ws (weight n (m n) (a n) s).1 (o s) (mul_nonneg ap dp) x q
  refine (start_read215 (l:=l) (W n s) _ v e σ c).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) dp))
  exact le_of_eq (by ring)

end
end SlabHeat3D.EulerSum
