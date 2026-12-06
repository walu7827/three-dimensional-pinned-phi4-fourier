import SlabHeat3D.Seed215Inputs
import SlabHeat3D.Seed217Board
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
/-- R24 (215) and (217) on every admissible sequence. The same constant
works for both bounds at all levels, and the level-zero majorant tends
to zero uniformly over the displayed choices, including the delay. -/
theorem physical217 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : Continuous w) :
    ∃ c : ℝ,0≤c ∧ ∃ err : ℕ → ℝ,Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ K : ℕ,∀ r ∈ Icc (0:ℝ) B,∀ h : ℝ,0≤h → h≤(B-r)*n →
        let Z := state214 (W n s) (ε n) P Q K (start214 (l:=l) y) w
        reads215 (W n s) h (Z 0 r) (err n) ∧
        ∀ i : ℕ,layerSize (Z i r)≤Real.exp (c*((i:ℝ)+1)^6)*product215 l K i ∧
          reads215 (W n s) h (Z i r)
            (Real.exp (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*delay193 h) := by
  obtain ⟨A,ap,read⟩ := seed_reads215 p a scale hd aspect hb g hg u l P₀ Q₀
  obtain ⟨H,hp,seed⟩ := seeds215 p a scale hd aspect hb g hg u l P₀ Q₀
  obtain ⟨L,lp,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨E,C,ep,_,cp,d⟩ := slab_position_decay p (show 0≤2*B+1 by linarith) hd
  obtain ⟨S,_,small⟩ := board190_scale a scale
  obtain ⟨G,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cw.continuousOn (s:=Icc (0:ℝ) B))
  have gp := (norm_nonneg _).trans (bound 0 ⟨le_rfl,hb.le⟩)
  let b := |ℓ|+1
  have bp : 0≤b := by unfold b; positivity
  have t : ∀ᶠ n : ℕ in atTop,(n:ℝ)*ε n^2≤b :=
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _))
  have tp : 0≤threeCost ν C := Real.sqrt_nonneg _
  obtain ⟨Z,zp,outer⟩ := outside_cost215 p P Q (b*B)
  let R := Real.exp (b*B*L)^(2*l+4)*(Z*(G*A))
  have rp : 0≤R := by unfold R; positivity
  obtain ⟨c,cp',base,step⟩ := allowance215 l (X:=b*B*L)
    (T:=max (threeCost ν C*Real.sqrt (b*(B+1))) (markCost215 ν C B b Z))
    (D:=max (B*((Real.exp (b*B*L))^(2*l+4)*(G*H))) (B*R))
    (by positivity) (le_trans (by positivity) (le_max_left ..)) (le_trans (by positivity) (le_max_right ..))
  refine ⟨c,cp',fun n => R*mean217 B n,by simpa using (mean_zero217 hb).const_mul R,?_⟩
  filter_upwards [seed,read,op,small,growing_coupling_small ep S,t,aspect,eventually_gt_atTop 0]
    with n v q o sm e bn ar hn
  obtain ⟨s,h⟩ := v
  have decay (t : ℝ) (ht : t ∈ Icc (0:ℝ) (B*n)) :
      positionMaximum (W n s) (W n s)⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)) := by
    refine d n (m n) ar _ (a n) (e _ sm) s t ht.1 (ht.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have time (t : ℝ) (ht : t ∈ Icc (0:ℝ) (B*n)) : ε n^2*t≤b*B := by
    refine (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans ?_
    rw [mul_comm B (n:ℝ)]
    exact window215 bn ⟨hb.le,le_rfl⟩
  refine ⟨s,?_⟩
  intro η f hf x hx y hy K r hr z hp win
  exact board217 p (a n) s P Q K (start214 (l:=l) y) hn bn cp zp ap (o s) decay
    (fun t ht => outer n (m n) (a n) s t ht.1 (time t ht)) cw bound
    (h η f hf x hx y hy) (q s η f hf x hx y hy) base step r hr z hp win

end
end SlabHeat3D.EulerSum
