import SlabHeat3D.Same220Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable (ez : Tendsto ε atTop (𝓝 0)) (k : ℕ) {D t : ℝ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Xₙ" => fun n => ComplexSlots (Jₙ n) (k+3)

include p a scale in
theorem periodic_bound220 (P Q : RealPoly211) :
    ∃ f : ℝ,0≤f ∧ ∀ᶠ n in atTop,∀ _s : 3*ε n<ν^4,
      ‖(periodic220 ν P Q : Matrix (Jₙ n) (Jₙ n) ℝ)‖≤f := by
  obtain ⟨c,cp,t⟩ := (board_approx211 (ν:=ν) P Q).bound
  obtain ⟨d,dp,h⟩ := symbol_bound206 (diagonal_cont206 p) (diagonal_real206 p)
  refine ⟨c+d,add_nonneg cp dp,?_⟩
  filter_upwards [(coupling198 a scale).eventually (eventually_comap.mp t)] with n q s
  exact (norm_sub_le _ _).trans (add_le_add
    (q (⟨n,m n,inferInstance,ε n,p,a n,s,0,le_rfl,le_rfl⟩ : Sample205 ν 0) rfl).2 (h n (m n)))

include a scale in
private theorem allowance220 (B b g f : ℝ) (tp : 0<t) :
    let L := ((k+3:ℕ):ℝ)
    ∃ u : ℝ,0<u ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)*ε n^2
      let r := N*(L*(3*u)+L*(g*((Real.sqrt n)⁻¹*b)))+|N-ℓ| *(L*(f*b))
      readCost218 B k*r+N*rate213 ν B (k+1) (B*(L*(g*b))^2) (ε n) n≤t := by
  intro L
  obtain ⟨u,up,pay⟩ := tune220 (readCost218 B k*ℓ*L*3) (half_pos tp)
  refine ⟨u,up,?_⟩
  have z : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹*b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mul_const b
  have lim := (((scale.mul ((tendsto_const_nhds (x:=L*(3*u))).add
    ((z.const_mul g).const_mul L))).add ((scale.sub_const ℓ).abs.mul_const (L*(f*b)))).const_mul
      (readCost218 B k)).add
        (scale.mul (rate_zero213 (coupling198 a scale) ν B (k+1) (B*(L*(g*b))^2)))
  apply lim.eventually_le_const
  simp only [sub_self,abs_zero,mul_zero,zero_mul,add_zero]
  exact (lt_of_eq_of_lt (by ring) (pay.trans_lt (half_lt_self tp)))

variable (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include scale hd aspect in
/-- R23 (205), polynomial replacement and the two orders in (207)
on curves satisfying (219). Only the pairing of the commutator is small. -/
theorem replace_same220 {B : ℝ} (hb : 0<B) (P Q : RealPoly211) {b : ℝ} (bp : 0≤b) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x v : ℝ → Xₙ n,Continuous v → (∀ r,HasDerivAt x (v r) r) →
      (∀ r ∈ Icc (0:ℝ) B,∀ y,y=x r ∨ y=v r → tensorEstimate201 (W n s) 0 y b) →
      let F := read218 (k:=k) (M:=m n) p (a n) s B
      ‖((n:ℝ)*ε n^2) • F (grade214 (open220 (W n s) B P Q) (k+2) ∘ x)-
        ℓ • F (grade214 (periodic220 ν P Q) (k+2) ∘ x)‖≤t := by
  obtain ⟨g,gp,z⟩ := symbol_bound206 (exchange_cont206 p) (exchange_real206 p)
  obtain ⟨f,fp,d⟩ := periodic_bound220 (m:=m) p a scale P Q
  obtain ⟨u,up,pay⟩ := allowance220 (ν:=ν) a scale k B b g f tp
  have ez := coupling198 a scale
  filter_upwards [d,pay,eventually_gt_atTop 0,
    tiny220 ez (Real.exp (fullGradeExponent ν 1*(((k+5:ℕ):ℝ)+1)^4)),
    tiny220 ez (Real.exp (fullGradeExponent ν 1*(((k+3:ℕ):ℝ)+1)^4)),
    transfer211 (m:=m) p a scale P Q 0 b up,
    board_limit205 p a scale hd aspect (show 0<2*B by positivity) 0 b up,
    comm_limit207 (m:=m) p a scale 0 b up] with n d pay hn sm sm' poly bulk comm
  intro s x v cv dx h
  let L := ((k+3:ℕ):ℝ)
  let N := (n:ℝ)*ε n^2
  let r := N*(L*(3*u)+L*(g*((Real.sqrt n)⁻¹*b)))+|N-ℓ| *(L*(f*b))
  have rp : 0≤r := by unfold r N L; positivity
  refine (paired_same220 p (a n) s P Q hn hb sm sm' cv dx (D:=L*(g*b)) rp ?_).trans pay
  intro w hw y hy
  have q := h w hw y hy
  refine ⟨(slots_size219 (Z206 ν) y).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (z n (m n)) q.1 (layer_size_nonneg _) gp)
      (Nat.cast_nonneg _)),?_⟩
  exact point_same220 p (a n) s P Q y gp fp (z n (m n)) (d s) q
    (local_sum220 p (a n) s P Q y (fun i => (poly s _ i y q).le)
      (fun i => (bulk s _ i y q).le) (fun i => (comm s _ i y q).le))

end
end SlabHeat3D.EulerSum
